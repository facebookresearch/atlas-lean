/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Data.Finset.Card

/-!
# Word accesses of a circular queue

The buffer occupies a contiguous interval of words. Each successful enqueue or dequeue accesses
one element; the head and occupancy are control state, not additional word requests. The buffer
need not start or end on a cache-line boundary. No values are needed to determine its addresses.

## References

* M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*,
  FOCS 1999, §4, Lemma 5.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CircularQueueCache

/-- An operation on the element storage of a contiguous circular queue. -/
inductive Op where
  /-- Write at the tail; illegal if the buffer is full. -/
  | enqueue
  /-- Read and advance the head; illegal if the buffer is empty. -/
  | dequeue
  deriving DecidableEq, Repr

/-- A queue with `slots` element locations. `head` is the next location to dequeue and `used`
is its occupancy, which may range from zero to the full capacity. -/
structure State (slots : ℕ) where
  /-- Offset of the first occupied element, or the next insertion when empty. -/
  head : Fin slots
  /-- Number of elements present. The representation permits a full queue. -/
  used : Fin (slots + 1)
  deriving DecidableEq, Repr

variable {slots : ℕ}

/-- For one legal operation, return the accessed offset and the next queue state. If
`used < slots`, an enqueue writes offset `(head + used) % slots` and raises `used` by one. If
`0 < used`, a dequeue reads offset `head`, moves `head` to `(head + 1) % slots` and lowers `used`
by one. Otherwise (overflow or underflow) the result is `none`. Since the tail wraps modulo the
capacity, inserting at the last word can be followed by inserting at the first word. -/
def step (s : State slots) : Op → Option (Fin slots × State slots)
  | .enqueue =>
    if h : s.used.val < slots then
      let tail : Fin slots := ⟨(s.head.val + s.used.val) % slots,
        Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩
      some (tail, ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩)
    else none
  | .dequeue =>
    if 0 < s.used.val then
      let next : Fin slots := ⟨(s.head.val + 1) % slots,
        Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩
      some (s.head, ⟨next, ⟨s.used.val - 1, by have := s.used.isLt; omega⟩⟩)
    else none

/-- Requested word addresses in operation order, starting with the queue state `s`: an operation
whose `step` accesses offset `off` contributes the address `base + off`. The result is `none` if
any operation is illegal. -/
def addresses (base : ℕ) (s : State slots) : List Op → Option (List ℕ)
  | [] => some []
  | op :: ops => do
    let (off, next) ← step s op
    let rest ← addresses base next ops
    return (base + off.val) :: rest

/-- Legal traces record exactly one address for each queue operation. -/
theorem length_addresses {base : ℕ} {s : State slots} {ops : List Op} {xs : List ℕ}
    (h : addresses base s ops = some xs) : xs.length = ops.length := by
  induction ops generalizing s xs with
  | nil => simp [addresses] at h; subst xs; rfl
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at h
    | some res =>
      rcases res with ⟨i, t⟩
      cases ht : addresses base t ops with
      | none => simp [addresses, hs, ht] at h
      | some ys =>
        simp [addresses, hs, ht] at h
        subst xs
        simpa using ih ht

/-- Every accessed word lies in the contiguous buffer, regardless of wraparound. -/
theorem mem_addresses {base : ℕ} {s : State slots} {ops : List Op} {xs : List ℕ}
    (h : addresses base s ops = some xs) {x : ℕ} (hx : x ∈ xs) : base ≤ x ∧ x < base + slots := by
  induction ops generalizing s xs with
  | nil => simp [addresses] at h; subst xs; simp at hx
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at h
    | some res =>
      rcases res with ⟨i, t⟩
      cases ht : addresses base t ops with
      | none => simp [addresses, hs, ht] at h
      | some ys =>
        have heq : (base + i.val) :: ys = xs := by simpa [addresses, hs, ht] using h
        rw [← heq] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have := i.isLt
          omega
        · exact ih ht hx

open OfflineCaching

private theorem misses_when_resident (capacity : ℕ) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ capacity) (requests resident : List ℕ)
    (hr : ∀ x ∈ requests, x ∈ blocks) (hc : ∀ x ∈ resident, x ∈ blocks)
    (hn : resident.Nodup) :
    misses (furthestInFuture capacity requests resident).1 + resident.length ≤ blocks.card := by
  induction requests generalizing resident with
  | nil =>
    rw [furthestInFuture_nil]
    have hs : resident.toFinset ⊆ blocks := fun x hx ↦ hc x (List.mem_toFinset.mp hx)
    simpa [misses, List.toFinset_card_of_nodup hn] using Finset.card_le_card hs
  | cons x xs ih =>
    have hx : x ∈ blocks := hr x (by simp)
    have ht : ∀ y ∈ xs, y ∈ blocks := fun y hy ↦ hr y (List.mem_cons_of_mem _ hy)
    have hs : resident.toFinset ⊆ blocks := fun y hy ↦ hc y (List.mem_toFinset.mp hy)
    have hc' : resident.length ≤ capacity :=
      (List.toFinset_card_of_nodup hn).symm.le.trans ((Finset.card_le_card hs).trans hfit)
    have next := furthestInFuture_cons capacity x xs resident hn hc'
    by_cases hmem : x ∈ resident
    · rw [next.1 hmem]
      simpa [misses, List.countP_cons] using ih resident ht hc hn
    · have hlt : resident.toFinset ⊂ blocks :=
        (Finset.ssubset_iff_of_subset hs).mpr ⟨x, hx, by simpa using hmem⟩
      have hroom : resident.length < capacity := by
        rw [← List.toFinset_card_of_nodup hn]
        exact (Finset.card_lt_card hlt).trans_le hfit
      have hi := ih (x :: resident) ht (fun y hy ↦
        (List.mem_cons.mp hy).elim (fun he ↦ he ▸ hx) (hc y)) (List.nodup_cons.mpr ⟨hmem, hn⟩)
      rw [next.2.2.1 hmem hroom]
      simpa [misses, List.countP_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

/-- **A queue whose buffer fits in the cache.** If the entire buffer lies in a set of `blocks`
cache lines that fit simultaneously, a legal sequence incurs at most `blocks.card` cold misses,
regardless of its length. In particular, when both lines fit (`2 ≤ cache.lineCapacity`), a buffer
spanning two lines fetches at most two lines. -/
theorem cacheMisses_le_of_buffer_fits (cache : IdealCache.Config) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ cache.lineCapacity) {base : ℕ} {s : State slots} {ops : List Op}
    {xs : List ℕ} (h : addresses base s ops = some xs)
    (hbuffer : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks) :
    cache.cacheMisses xs ≤ blocks.card := by
  have hall : ∀ b ∈ cache.lineRequests xs, b ∈ blocks := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact hbuffer x (mem_addresses h hx).1 (mem_addresses h hx).2
  simpa [IdealCache.Config.cacheMisses, IdealCache.Config.run] using
    misses_when_resident cache.lineCapacity blocks hfit (cache.lineRequests xs) [] hall
      (by simp) (by simp)

open OfflineCaching

private def jump (a b : ℕ) : ℕ := if a = b then 0 else 1

private def changes (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => changes f n + jump (f n) (f (n + 1))

private theorem changes_add (f : ℕ → ℕ) (a b : ℕ) :
    changes f (a + b) = changes f a + changes (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [changes]
  | succ b ih =>
    change changes f (a + b) + jump (f (a + b)) (f (a + b + 1)) =
      changes f a + (changes (fun k => f (a + k)) b + jump (f (a + b)) (f (a + (b + 1))))
    rw [ih, Nat.add_assoc, Nat.add_assoc a b 1]

private theorem changes_first (f : ℕ → ℕ) (n : ℕ) :
    changes f (n + 1) = jump (f 0) (f 1) + changes (fun k => f (k + 1)) n := by
  simpa only [Nat.add_comm 1, changes, Nat.zero_add] using changes_add f 1 n

private def line (base slots L start k : ℕ) : ℕ := (base + (start + k) % slots) / L

private theorem one_crossing {L k : ℕ} (x : ℕ) (hL : 0 < L) (hk : k ≤ L) :
    (x + k) / L - x / L ≤ 1 := by
  have le := Nat.div_le_div_right (Nat.add_le_add_left hk x) (c := L)
  rw [Nat.add_div_right x hL] at le; omega

private theorem rise {b x y : ℕ} (bx : b ≤ x) (xy : x ≤ y) :
    x - b + jump x y ≤ y - b := by unfold jump; split <;> omega

-- In a block of at most L advances there is at most one wrap. The integer rank is
-- 0 or 1 before the wrap and 2 or 3 after it, even with unaligned endpoints.
private theorem short_changes {slots L s n : ℕ} (base : ℕ) (hs : s < slots) (hL : 0 < L)
    (large : L ≤ slots) (hn : n ≤ L) : changes (line base slots L s) n ≤ 3 := by
  let r (k : ℕ) := if s + k < slots then (base + s + k) / L - (base + s) / L
    else 2 + ((base + (s + k - slots)) / L - base / L)
  have wrapped (k : ℕ) (hk : k ≤ L) (w : slots ≤ s + k) : (s + k) % slots = s + k - slots :=
    (Nat.mod_eq_sub_mod w).trans (Nat.mod_eq_of_lt (by omega))
  have inc (k : ℕ) (hk : k < n) :
      r k + jump (line base slots L s k) (line base slots L s (k + 1)) ≤ r (k + 1) := by
    by_cases h : s + k < slots
    · by_cases h' : s + (k + 1) < slots
      · simp only [r, h, h', ↓reduceIte, line, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']
        simp only [← Nat.add_assoc]
        apply rise <;> apply Nat.div_le_div_right <;> omega
      · have small := one_crossing (base + s) hL (show k ≤ L by omega)
        have jle : jump (line base slots L s k) (line base slots L s (k + 1)) ≤ 1 := by
          unfold jump; split <;> omega
        simp only [r, h, h', ↓reduceIte]; omega
    · have h' : ¬ s + (k + 1) < slots := by omega
      simp only [r, h, h', ↓reduceIte, line, wrapped k (by omega) (by omega),
        wrapped (k + 1) (by omega) (by omega)]
      have step := rise (b := base / L) (x := (base + (s + k - slots)) / L)
        (y := (base + (s + (k + 1) - slots)) / L) (Nat.div_le_div_right (by omega))
        (Nat.div_le_div_right (by omega))
      omega
  have bound (k : ℕ) (hk : k ≤ n) : changes (line base slots L s) k ≤ r k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [changes]; exact (Nat.add_le_add_right (ih (by omega)) _).trans (inc _ (by omega))
  apply (bound n le_rfl).trans
  unfold r; split
  · exact (one_crossing _ hL hn).trans (by decide)
  · have small := one_crossing base hL (show s + n - slots ≤ L by omega); omega

private theorem circular_changes {slots L : ℕ} (base : ℕ) (hL : 0 < L) (large : L ≤ slots)
    (n s : ℕ) (hs : s < slots) : changes (line base slots L s) n ≤ 3 * (1 + n / L) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hn : n ≤ L
    · apply (short_changes base hs hL large hn).trans
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_right _ _
    · have sum : L + (n - L) = n := by omega
      have split := changes_add (line base slots L s) L (n - L)
      rw [sum] at split
      have shift : (fun k => line base slots L s (L + k)) =
          line base slots L ((s + L) % slots) := by
        funext k; simp only [line, Nat.mod_add_mod, Nat.add_assoc]
      rw [shift] at split
      have first := short_changes base hs hL large (le_refl L)
      have rest := ih (n - L) (by omega) ((s + L) % slots) (Nat.mod_lt _ (by omega))
      have div := Nat.div_eq_sub_div hL (show L ≤ n by omega)
      omega


private def absent (c : List ℕ) (x : ℕ) : ℕ := if x ∈ c then 0 else 1

-- On a full miss there is a legal victim different from the other cursor's line.
-- This does not prefetch: a cold cursor is protected only after its first request.
private theorem fetch_keep {cap : ℕ} (two : 2 ≤ cap) (c : List ℕ) (nd : c.Nodup)
    (fits : c.length ≤ cap) (x other : ℕ) : ∃ ev c', (cacheLTS cap).Tr c ev c' ∧
      ev.request = x ∧ misses [ev] = absent c x ∧ x ∈ c' ∧ (other ∈ c → other ∈ c') := by
  by_cases hit : x ∈ c
  · exact ⟨.hit x, c, ⟨hit, .refl _⟩, rfl, by simp [misses, absent, hit, CacheEvent.isMiss],
      hit, id⟩
  by_cases room : c.length < cap
  · exact ⟨.miss x none, x :: c, ⟨hit, Or.inr ⟨room, .refl _⟩⟩, rfl,
      by simp [misses, absent, hit, CacheEvent.isMiss], List.mem_cons_self,
      List.mem_cons_of_mem _⟩
  have full : c.length = cap := by omega
  have victim : ∃ v ∈ c, v ≠ other := by
    by_contra! h
    have sub : c.toFinset ⊆ {other} :=
      fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
    have bound := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd, Finset.card_singleton] at bound; omega
  obtain ⟨v, hv, ne⟩ := victim
  exact ⟨.miss x (some v), x :: c.erase v, ⟨by omega, hit, full, hv, .refl _⟩, rfl,
    by simp [misses, absent, hit, CacheEvent.isMiss], List.mem_cons_self,
    fun hc => List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne.symm).mpr hc)⟩

private theorem charge {c c' : List ℕ} {x y other : ℕ} (now : x ∈ c')
    (keep : other ∈ c → other ∈ c') :
    absent c' y + absent c' other ≤ jump x y + absent c other := by
  have one : absent c' y ≤ jump x y := by
    by_cases eq : x = y
    · subst y; simp [absent, jump, now]
    · simp only [absent, jump, eq, ↓reduceIte]; split <;> omega
  have two : absent c' other ≤ absent c other := by
    by_cases h : other ∈ c
    · simp [absent, h, keep h]
    · simp only [absent, h, ↓reduceIte]; split <;> omega
  omega

private def interleave : List Op → (ℕ → ℕ) → (ℕ → ℕ) → List ℕ
  | [], _, _ => []
  | .dequeue :: os, f, g => f 0 :: interleave os (fun k => f (k + 1)) g
  | .enqueue :: os, f, g => g 0 :: interleave os f (fun k => g (k + 1))

private theorem serve {cap : ℕ} (two : 2 ≤ cap) (os : List Op) (f g : ℕ → ℕ)
    (c : List ℕ) (nd : c.Nodup) (fits : c.length ≤ cap) :
    ∃ es final, (cacheLTS cap).MTr c es final ∧ es.map CacheEvent.request = interleave os f g ∧
      misses es ≤ absent c (f 0) + absent c (g 0) +
        changes f (os.count .dequeue) + changes g (os.count .enqueue) := by
  have misses_append (xs ys : List (CacheEvent ℕ)) : misses (xs ++ ys) = misses xs + misses ys := by
    simp only [misses, List.countP_append]
  induction os generalizing f g c with
  | nil => exact ⟨[], c, .refl, rfl, Nat.zero_le _⟩
  | cons op os ih =>
    cases op with
    | dequeue =>
      obtain ⟨e, c', step, req, price, now, keep⟩ := fetch_keep two c nd fits (f 0) (g 0)
      have good := cacheLTS_valid step nd fits
      obtain ⟨es, z, path, eq, bound⟩ := ih (fun k => f (k + 1)) g c' good.1 good.2
      refine ⟨e :: es, z, .stepL step path, by simp [interleave, req, eq], ?_⟩
      have ch := charge (y := f 1) now keep
      change misses ([e] ++ es) ≤ _; rw [misses_append, price]
      rw [List.count_cons_self, List.count_cons_of_ne (by decide : Op.dequeue ≠ .enqueue),
        changes_first]
      change misses es ≤ absent c' (f 1) + absent c' (g 0) + _ + _ at bound
      omega
    | enqueue =>
      obtain ⟨e, c', step, req, price, now, keep⟩ := fetch_keep two c nd fits (g 0) (f 0)
      have good := cacheLTS_valid step nd fits
      obtain ⟨es, z, path, eq, bound⟩ := ih f (fun k => g (k + 1)) c' good.1 good.2
      refine ⟨e :: es, z, .stepL step path, by simp [interleave, req, eq], ?_⟩
      have ch := charge (y := g 1) now keep
      change misses ([e] ++ es) ≤ _; rw [misses_append, price]
      rw [List.count_cons_of_ne (by decide : Op.enqueue ≠ .dequeue), List.count_cons_self,
        changes_first]
      change misses es ≤ absent c' (f 0) + absent c' (g 1) + _ + _ at bound
      omega


private def tailOffset {slots : ℕ} (s : State slots) : ℕ := (s.head.val + s.used.val) % slots

private theorem cursor_step {slots : ℕ} {s t : State slots} {off : Fin slots} {op : Op}
    (ok : step s op = some (off, t)) :
    match op with
    | .dequeue => off = s.head ∧ t.head.val = (s.head.val + 1) % slots ∧ tailOffset t = tailOffset s
    | .enqueue => off.val = tailOffset s ∧ t.head = s.head ∧
        tailOffset t = (tailOffset s + 1) % slots := by
  cases op with
  | dequeue =>
    by_cases live : 0 < s.used.val
    · simp only [step, live] at ok
      obtain ⟨rfl, rfl⟩ := ok
      refine ⟨rfl, rfl, ?_⟩
      change (((s.head.val + 1) % slots) + (s.used.val - 1)) % slots = _
      rw [Nat.mod_add_mod,
        show s.head.val + 1 + (s.used.val - 1) = s.head.val + s.used.val by omega]
      rfl
    · simp [step, live] at ok
  | enqueue =>
    by_cases room : s.used.val < slots
    · simp only [step, room, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨rfl, rfl, by simp [tailOffset, Nat.mod_add_mod, Nat.add_assoc]⟩
    · simp [step, room] at ok

private theorem shift_line (base slots L x : ℕ) :
    line base slots L ((x + 1) % slots) = fun k => line base slots L x (k + 1) := by
  funext k; simp only [line, Nat.mod_add_mod]; congr 3; omega

private theorem trace_lines {slots base : ℕ} (cache : IdealCache.Config) (s : State slots)
    (os : List Op) (xs : List ℕ) (ok : addresses base s os = some xs) :
    cache.lineRequests xs = interleave os (line base slots cache.lineWords s.head.val)
      (line base slots cache.lineWords (tailOffset s)) := by
  induction os generalizing s xs with
  | nil => simp [addresses] at ok; subst xs; rfl
  | cons op os ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at ok
    | some pair =>
      obtain ⟨off, t⟩ := pair
      cases ht : addresses base t os with
      | none => simp [addresses, hs, ht] at ok
      | some ys =>
        have eq : (base + off.val) :: ys = xs := by simpa [addresses, hs, ht] using ok
        subst xs
        change cache.lineOf (base + off.val) :: cache.lineRequests ys = _
        rw [ih t ys ht]
        have cursor := cursor_step hs
        cases op with
        | dequeue =>
          obtain ⟨hoff, hhead, htail⟩ := cursor
          rw [interleave, hoff, hhead, htail, shift_line]
          simp [line, IdealCache.Config.lineOf, Nat.mod_eq_of_lt s.head.isLt]
        | enqueue =>
          obtain ⟨hoff, hhead, htail⟩ := cursor
          rw [interleave, hoff, hhead, htail, shift_line]
          simp [line, tailOffset, IdealCache.Config.lineOf]

/-- **An explicit cache bound for the interleaved circular queue.** Let `d` and `e` be the
numbers of legal dequeues and enqueues and `L` the line length. From a cold cache fitting
at least two lines, the whole address trace incurs at most
$8+3(\lfloor d/L\rfloor+\lfloor e/L\rfloor)$ misses. The buffer need not be aligned or
have length divisible by `L`; the count is not a spacing assertion about consecutive misses.

Source: Frigo, Leiserson, Prokop and Ramachandran, [§4, Lemma 5](https://www.fftw.org/~athena/papers/FrigoLePr99.ps.gz),
for the two-cursor amortized bound. The explicit constants and wraparound accounting are
derived here. -/
public theorem cacheMisses_le_cursor_counts (cache : IdealCache.Config)
    (two : 2 ≤ cache.lineCapacity)
    {base slots : ℕ} {s : State slots} {ops : List Op} {xs : List ℕ}
    (ok : addresses base s ops = some xs) : cache.cacheMisses xs ≤
      8 + 3 * (ops.count .dequeue / cache.lineWords + ops.count .enqueue / cache.lineWords) := by
  let L := cache.lineWords
  have pos : 0 < L := cache.lineWords_pos
  have slotsPos := Nat.zero_lt_of_lt s.head.isLt
  by_cases small : slots ≤ L
  · let b := base / L
    let blocks : Finset ℕ := {b, b + 1}
    have card : blocks.card ≤ 2 := by simp [blocks]
    have all (x : ℕ) (lo : base ≤ x) (hi : x < base + slots) : cache.lineOf x ∈ blocks := by
      have low := Nat.div_le_div_right (c := L) lo
      have high := Nat.div_le_div_right (c := L) (show x ≤ base + L by omega)
      rw [Nat.add_div_right base pos] at high
      change x / L ∈ ({base / L, base / L + 1} : Finset ℕ)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact (cacheMisses_le_of_buffer_fits cache blocks (card.trans two) ok all).trans (by omega)
  · let f := line base slots L s.head.val
    let g := line base slots L (tailOffset s)
    obtain ⟨es, final, path, req, bound⟩ := serve two ops f g [] (by simp) (by simp)
    have req' := trace_lines cache s ops xs ok
    have best := cache.cacheMisses_le xs es final path (req.trans req'.symm)
    have d := circular_changes base pos (by omega : L ≤ slots) (ops.count .dequeue) s.head.val
      s.head.isLt
    have e := circular_changes base pos (by omega : L ≤ slots) (ops.count .enqueue) (tailOffset s)
      (Nat.mod_lt _ slotsPos)
    simp only [absent, List.not_mem_nil, ↓reduceIte] at bound
    change changes f _ ≤ 3 * (1 + ops.count .dequeue / cache.lineWords) at d
    change changes g _ ≤ 3 * (1 + ops.count .enqueue / cache.lineWords) at e
    omega

/-- **Circular queues cost one miss per line, amortized.** There is a uniform natural constant
`K` such that `r` legal enqueue and dequeue operations on a contiguous circular buffer cost at
most `K * (1 + r / L)` misses with cold optimal replacement, whenever at least two lines of
`L` words fit. The division is natural-number division. A trace can have consecutive misses
at a wrap; this is a bound on the total, not a minimum spacing between misses.

Source: Frigo, Leiserson, Prokop and Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999,
§4, Lemma 5. -/
theorem cacheMisses_amortized : ∃ K : ℕ, ∀ (cache : IdealCache.Config),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : State slots) (ops : List Op)
    (xs : List ℕ), addresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  refine ⟨8, fun cache two base slots start ops xs ok => ?_⟩
  have bound := cacheMisses_le_cursor_counts cache two ok
  have d := Nat.div_le_div_right (c := cache.lineWords)
    (List.count_le_length (a := Op.dequeue) (l := ops))
  have e := Nat.div_le_div_right (c := cache.lineWords)
    (List.count_le_length (a := Op.enqueue) (l := ops))
  omega

end Cslib.Algorithms.Lean.CircularQueueCache
