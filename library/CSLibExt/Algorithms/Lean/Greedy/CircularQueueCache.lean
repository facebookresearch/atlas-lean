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

private theorem exists_victim_ne {cache : List ℕ} (hn : cache.Nodup) (hlen : 2 ≤ cache.length)
    (keep : Option ℕ) : ∃ v ∈ cache, keep ≠ some v := by
  match cache, hn, hlen with
  | x :: y :: _, hn, _ =>
    have hxy : x ≠ y := (List.nodup_cons.mp hn).1 ∘ fun h => h ▸ List.mem_cons_self
    by_cases hx : keep = some x
    · refine ⟨y, List.mem_cons_of_mem x List.mem_cons_self, ?_⟩
      rw [hx]
      intro hy
      exact hxy (Option.some.inj hy)
    · exact ⟨x, List.mem_cons_self, hx⟩

private theorem two_slot_step {cap : ℕ} (hcap : 2 ≤ cap) (req : ℕ)
    (a b : Option ℕ) (cache : List ℕ)
    (hn : cache.Nodup) (hlen : cache.length ≤ cap)
    (ha : ∀ x, a = some x → x ∈ cache) (hb : ∀ x, b = some x → x ∈ cache) :
    ∃ (ev : CacheEvent ℕ) (cache' : List ℕ),
      (cacheLTS cap).Tr cache ev cache' ∧
      ev.request = req ∧
      cache'.Nodup ∧ cache'.length ≤ cap ∧
      req ∈ cache' ∧ (∀ x, b = some x → x ∈ cache') ∧
      (misses [ev] ≤ if a = some req then 0 else 1) := by
  by_cases hmem : req ∈ cache
  · exact ⟨.hit req, cache, ⟨hmem, List.Perm.refl _⟩, rfl, hn, hlen, hmem, hb, by
      simp [misses]⟩
  · have hne : a ≠ some req := fun h => hmem (ha req h)
    by_cases hroom : cache.length < cap
    · refine ⟨.miss req none, req :: cache,
        ⟨hmem, Or.inr ⟨hroom, List.Perm.refl _⟩⟩, rfl,
        List.nodup_cons.mpr ⟨hmem, hn⟩, by simp; omega,
        List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (hb x hx), ?_⟩
      simp [misses, hne]
    · have hfull : cache.length = cap := by omega
      obtain ⟨v, hv, hvb⟩ := exists_victim_ne hn (by omega) b
      have herase_nodup : (cache.erase v).Nodup := hn.erase v
      have hreq_erase : req ∉ cache.erase v := fun h => hmem (List.mem_of_mem_erase h)
      have hlen' : (req :: cache.erase v).length ≤ cap := by
        simp [List.length_erase_of_mem hv]
        omega
      refine ⟨.miss req (some v), req :: cache.erase v,
        ⟨by omega, hmem, hfull, hv, List.Perm.refl _⟩, rfl,
        List.nodup_cons.mpr ⟨hreq_erase, herase_nodup⟩, hlen',
        List.mem_cons_self, ?_, ?_⟩
      · intro x hx
        have hxv : x ≠ v := fun h => hvb (h ▸ hx)
        exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxv).mpr (hb x hx))
      · simp [misses, hne]

private def lineSteps (base slots L p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    (if (base + p % slots) / L = (base + (p + 1) % slots) / L then 0 else 1) +
      lineSteps base slots L (p + 1) n

private def lineChanges (base slots L : ℕ) (prev : Option ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let cur := (base + p % slots) / L
    (if prev = some cur then 0 else 1) + lineChanges base slots L (some cur) (p + 1) n

private theorem lineChanges_congr_mod (base slots L : ℕ) (prev : Option ℕ) {p₁ p₂ : ℕ}
    (hmod : p₁ % slots = p₂ % slots) (n : ℕ) :
    lineChanges base slots L prev p₁ n = lineChanges base slots L prev p₂ n := by
  induction n generalizing prev p₁ p₂ with
  | zero => rfl
  | succ n ih =>
    have hmod' : (p₁ + 1) % slots = (p₂ + 1) % slots := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    simp [lineChanges, hmod, ih _ hmod']

private theorem lineChanges_eq_lineSteps (base slots L p n : ℕ) :
    lineChanges base slots L (some ((base + p % slots) / L)) (p + 1) n =
      lineSteps base slots L p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp [lineChanges, lineSteps, ih (p + 1)]

private theorem lineChanges_le_succ_lineSteps (base slots L : ℕ) (prev : Option ℕ) (p n : ℕ) :
    lineChanges base slots L prev p n ≤ 1 + lineSteps base slots L p n := by
  cases n with
  | zero => simp [lineChanges]
  | succ n =>
    simp only [lineChanges, lineChanges_eq_lineSteps]
    have h1 : (if prev = some ((base + p % slots) / L) then 0 else 1) ≤ 1 := by
      split_ifs <;> omega
    have hmono : lineSteps base slots L p n ≤ lineSteps base slots L p (n + 1) := by
      clear prev h1
      induction n generalizing p with
      | zero => simp [lineSteps]
      | succ n ih =>
        simp only [lineSteps]
        exact Nat.add_le_add_left (ih (p + 1)) _
    omega

private theorem lineSteps_add (base slots L p m n : ℕ) :
    lineSteps base slots L p (m + n) =
      lineSteps base slots L p m + lineSteps base slots L (p + m) n := by
  induction m generalizing p with
  | zero => simp [lineSteps]
  | succ m ih =>
    have h := ih (p + 1)
    rw [show p + (m + 1) = p + 1 + m by omega]
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp [lineSteps, h, Nat.add_assoc]

private theorem lineSteps_nowrap (base slots L : ℕ)
    (p k : ℕ) (hno : p % slots + k < slots) :
    lineSteps base slots L p k ≤
      (base + (p % slots + k)) / L - (base + p % slots) / L := by
  induction k generalizing p with
  | zero => simp [lineSteps]
  | succ k ih =>
    have hstep_mod : (p + 1) % slots = p % slots + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < slots), Nat.mod_eq_of_lt (by omega)]
    have hno' : (p + 1) % slots + k < slots := by omega
    have hih := ih (p + 1) hno'
    have hdiv_le₁ : (base + p % slots) / L ≤ (base + (p % slots + 1)) / L :=
      Nat.div_le_div_right (by omega)
    have hdiv_le₂ : (base + (p % slots + 1)) / L ≤ (base + (p % slots + (k + 1))) / L :=
      Nat.div_le_div_right (by omega)
    have hdiff : (if (base + p % slots) / L = (base + (p % slots + 1)) / L then 0 else 1) ≤
        (base + (p % slots + 1)) / L - (base + p % slots) / L := by
      split_ifs with heq <;> omega
    rw [lineSteps, hstep_mod]
    rw [hstep_mod, show p % slots + 1 + k = p % slots + (k + 1) by omega] at hih
    omega

private theorem lineSteps_le_three (base slots L : ℕ) (hL : 0 < L) (hLs : L ≤ slots)
    (p k : ℕ) (hk : k ≤ L) : lineSteps base slots L p k ≤ 3 := by
  have hs : 0 < slots := by omega
  by_cases hno : p % slots + k < slots
  · have h := lineSteps_nowrap base slots L p k hno
    have htop : (base + (p % slots + k)) / L ≤ (base + p % slots) / L + 1 := by
      calc (base + (p % slots + k)) / L ≤ (base + p % slots + L) / L :=
            Nat.div_le_div_right (by omega)
        _ = (base + p % slots) / L + 1 := Nat.add_div_right _ hL
    omega
  · set t := slots - 1 - p % slots
    have hpm : p % slots < slots := Nat.mod_lt p hs
    have ht_lt : t < k := by omega
    have hsplit : k = t + (1 + (k - t - 1)) := by omega
    rw [hsplit, lineSteps_add, lineSteps_add]
    have h1 : lineSteps base slots L p t ≤ 1 := by
      have h := lineSteps_nowrap base slots L p t (by omega)
      have htop : (base + (p % slots + t)) / L ≤ (base + p % slots) / L + 1 := by
        calc (base + (p % slots + t)) / L ≤ (base + p % slots + L) / L :=
              Nat.div_le_div_right (by omega)
          _ = (base + p % slots) / L + 1 := Nat.add_div_right _ hL
      omega
    have h2 : lineSteps base slots L (p + t) 1 ≤ 1 := by
      simp only [lineSteps]
      split_ifs <;> omega
    have hwrap : (p + t + 1) % slots = 0 := by
      have hd : p = slots * (p / slots) + p % slots := (Nat.div_add_mod p slots).symm
      rw [show p + t + 1 = slots * (p / slots + 1) by
        calc p + t + 1 = slots * (p / slots) + p % slots + t + 1 := by rw [← hd]
          _ = slots * (p / slots) + slots := by omega
          _ = slots * (p / slots + 1) := by rw [Nat.mul_succ]]
      exact Nat.mul_mod_right slots _
    have h3 : lineSteps base slots L (p + t + 1) (k - t - 1) ≤ 1 := by
      have h := lineSteps_nowrap base slots L (p + t + 1) (k - t - 1) (by omega)
      rw [hwrap] at h
      have htop : (base + (0 + (k - t - 1))) / L ≤ (base + 0) / L + 1 := by
        calc (base + (0 + (k - t - 1))) / L ≤ (base + 0 + L) / L :=
              Nat.div_le_div_right (by omega)
          _ = (base + 0) / L + 1 := Nat.add_div_right _ hL
      omega
    omega

private theorem lineSteps_bound (base slots L : ℕ) (hL : 0 < L) (hLs : L ≤ slots) (p n : ℕ) :
    lineSteps base slots L p n ≤ 3 * (n / L + 1) := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hn : n < L
    · have h := lineSteps_le_three base slots L hL hLs p n (by omega)
      calc lineSteps base slots L p n ≤ 3 := h
        _ = 3 * 1 := by omega
        _ ≤ 3 * (n / L + 1) := Nat.mul_le_mul_left 3 (Nat.le_add_left 1 (n / L))
    · have hLn : L ≤ n := by omega
      have hsplit : n = L + (n - L) := by omega
      rw [hsplit, lineSteps_add]
      have h1 := lineSteps_le_three base slots L hL hLs p L le_rfl
      have h2 := ih (n - L) (by omega) (p + L)
      have hdiv : (L + (n - L)) / L = (n - L) / L + 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ hL]
      rw [hdiv]
      omega

private theorem two_slot_sim (cache : IdealCache.Config) (hcap : 2 ≤ cache.lineCapacity)
    (base slots : ℕ) (s : State slots) (ops : List Op) (xs : List ℕ)
    (haddr : addresses base s ops = some xs)
    (hLine tLine : Option ℕ) (cur : List ℕ)
    (hn : cur.Nodup) (hlen : cur.length ≤ cache.lineCapacity)
    (hh : ∀ x, hLine = some x → x ∈ cur)
    (ht : ∀ x, tLine = some x → x ∈ cur) :
    ∃ (events : List (CacheEvent ℕ)) (final : List ℕ),
      (cacheLTS cache.lineCapacity).MTr cur events final ∧
      events.map CacheEvent.request = cache.lineRequests xs ∧
      misses events ≤
        lineChanges base slots cache.lineWords hLine s.head.val (ops.count .dequeue) +
        lineChanges base slots cache.lineWords tLine (s.head.val + s.used.val)
          (ops.count .enqueue) := by
  induction ops generalizing s xs hLine tLine cur with
  | nil =>
    simp only [addresses, Option.some.injEq] at haddr
    subst xs
    exact ⟨[], cur, Cslib.LTS.MTr.refl, rfl, by simp [misses, lineChanges]⟩
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [addresses, hs] at haddr
    | some res =>
      rcases res with ⟨off, next⟩
      cases hrest : addresses base next ops with
      | none => simp [addresses, hs, hrest] at haddr
      | some ys =>
        have hxs : (base + off.val) :: ys = xs := by simpa [addresses, hs, hrest] using haddr
        subst xs
        set L := cache.lineWords
        set req := cache.lineOf (base + off.val)
        cases op with
        | dequeue =>
          simp only [step] at hs
          split_ifs at hs with hpos
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨hoff, hnext⟩
          subst off next
          have hreq_eq : req = (base + s.head.val % slots) / L := by
            simp [req, IdealCache.Config.lineOf, L, Nat.mod_eq_of_lt s.head.isLt]
          obtain ⟨ev, cur', htr, hreq, hn', hlen', hmem', ht', hmiss⟩ :=
            two_slot_step hcap req hLine tLine cur hn hlen hh ht
          obtain ⟨evs, fin, hmtr, hreqs, hrest_miss⟩ :=
            ih ⟨⟨(s.head.val + 1) % slots, Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩,
                ⟨s.used.val - 1, by have := s.used.isLt; omega⟩⟩
              ys hrest (some req) tLine cur' hn' hlen'
              (fun x hx => Option.some.inj hx ▸ hmem') ht'
          refine ⟨ev :: evs, fin, Cslib.LTS.MTr.cons_iff.mpr ⟨cur', htr, hmtr⟩, ?_, ?_⟩
          · simp [IdealCache.Config.lineRequests, hreq, hreqs, req]
          · have htail_mod :
                ((s.head.val + 1) % slots + (s.used.val - 1)) % slots =
                  (s.head.val + s.used.val) % slots := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1
              omega
            have htail_eq := lineChanges_congr_mod base slots L tLine htail_mod (ops.count .enqueue)
            have hhead_eq := lineChanges_congr_mod base slots L (some req)
              (Nat.mod_mod (s.head.val + 1) slots) (ops.count .dequeue)
            have hcnt_d : (Op.dequeue :: ops).count .dequeue = ops.count .dequeue + 1 := by simp
            have hcnt_e : (Op.dequeue :: ops).count .enqueue = ops.count .enqueue := by simp
            have hmiss_cons : misses (ev :: evs) = misses [ev] + misses evs := by
              simp [misses, List.countP_cons]
              omega
            rw [hcnt_d, hcnt_e, hmiss_cons]
            rw [lineChanges]
            simp only [← hreq_eq]
            dsimp only at hrest_miss
            rw [htail_eq, hhead_eq] at hrest_miss
            omega
        | enqueue =>
          simp only [step] at hs
          split_ifs at hs with hsp
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨hoff, hnext⟩
          subst off next
          have hreq_eq : req = (base + (s.head.val + s.used.val) % slots) / L := by
            simp [req, IdealCache.Config.lineOf, L]
          obtain ⟨ev, cur', htr, hreq, hn', hlen', hmem', hh', hmiss⟩ :=
            two_slot_step hcap req tLine hLine cur hn hlen ht hh
          obtain ⟨evs, fin, hmtr, hreqs, hrest_miss⟩ :=
            ih ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩
              ys hrest hLine (some req) cur' hn' hlen' hh'
              (fun x hx => Option.some.inj hx ▸ hmem')
          refine ⟨ev :: evs, fin, Cslib.LTS.MTr.cons_iff.mpr ⟨cur', htr, hmtr⟩, ?_, ?_⟩
          · simp [IdealCache.Config.lineRequests, hreq, hreqs, req]
          · have hcnt_d : (Op.enqueue :: ops).count .dequeue = ops.count .dequeue := by simp
            have hcnt_e : (Op.enqueue :: ops).count .enqueue = ops.count .enqueue + 1 := by simp
            have hmiss_cons : misses (ev :: evs) = misses [ev] + misses evs := by
              simp [misses, List.countP_cons]
              omega
            rw [hcnt_d, hcnt_e, hmiss_cons]
            rw [lineChanges]
            simp only [← hreq_eq]
            dsimp only at hrest_miss
            rw [show s.head.val + (s.used.val + 1) = s.head.val + s.used.val + 1 by omega]
              at hrest_miss
            omega

/-- **Circular queues cost one miss per line, amortized.** There is a uniform natural constant
`K` such that `r` legal enqueue and dequeue operations on a contiguous circular buffer cost at
most `K * (1 + r / L)` misses with cold optimal replacement, whenever at least two lines of
`L` words fit. The division is natural-number division. A trace can have consecutive misses
at a wrap; this is a bound on the total, not a minimum spacing between misses.

Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*,
FOCS 1999, §4, Lemma 5][frigo1999cacheoblivious]. -/
theorem cacheMisses_amortized : ∃ K : ℕ, ∀ (cache : IdealCache.Config),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : State slots) (ops : List Op)
    (xs : List ℕ), addresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  refine ⟨8, fun cache hcap base slots start ops xs haddr => ?_⟩
  set L := cache.lineWords
  have hL : 0 < L := cache.lineWords_pos
  by_cases hsmall : slots ≤ L
  · let blocks : Finset ℕ := {base / L, base / L + 1}
    have hcard : blocks.card ≤ cache.lineCapacity := by
      have h2 : blocks.card ≤ 2 := Finset.card_le_two
      omega
    have hbuf : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks := by
      intro x hx1 hx2
      have hlow : base / L ≤ x / L := Nat.div_le_div_right hx1
      have hhigh : x / L ≤ base / L + 1 := by
        calc x / L ≤ (base + L) / L := Nat.div_le_div_right (by omega)
          _ = base / L + 1 := Nat.add_div_right _ hL
      have hmem : x / L = base / L ∨ x / L = base / L + 1 := by omega
      change x / L ∈ blocks
      rcases hmem with h | h <;> simp [blocks, h]
    have hle := cacheMisses_le_of_buffer_fits cache blocks hcard haddr hbuf
    have h2 : blocks.card ≤ 2 := Finset.card_le_two
    calc cache.cacheMisses xs ≤ blocks.card := hle
      _ ≤ 2 := h2
      _ ≤ 8 * 1 := by omega
      _ ≤ 8 * (1 + ops.length / cache.lineWords) := Nat.mul_le_mul_left 8 (Nat.le_add_right 1 _)
  · have hLs : L ≤ slots := by omega
    obtain ⟨events, final, hmtr, hreqs, hmiss⟩ :=
      two_slot_sim cache hcap base slots start ops xs haddr none none []
        (by simp) (by simp) (by simp) (by simp)
    have hopt := cache.cacheMisses_le xs events final hmtr hreqs
    have hd_step := lineChanges_le_succ_lineSteps base slots L none start.head.val
      (ops.count .dequeue)
    have he_step := lineChanges_le_succ_lineSteps base slots L none
      (start.head.val + start.used.val) (ops.count .enqueue)
    have hd_bd := lineSteps_bound base slots L hL hLs start.head.val (ops.count .dequeue)
    have he_bd := lineSteps_bound base slots L hL hLs (start.head.val + start.used.val)
      (ops.count .enqueue)
    have hcount_sum : ops.count .dequeue + ops.count .enqueue = ops.length := by
      clear haddr hmtr hreqs hmiss hopt hd_step he_step hd_bd he_bd
      induction ops with
      | nil => simp
      | cons op ops ih => cases op <;> simp <;> omega
    have hdiv_sum : ops.count .dequeue / L + ops.count .enqueue / L ≤ ops.length / L := by
      rw [← hcount_sum, Nat.le_div_iff_mul_le hL, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ L) (Nat.div_mul_le_self _ L)
    calc cache.cacheMisses xs ≤ misses events := hopt
      _ ≤ 8 + 3 * (ops.length / L) := by
          dsimp only [L] at hd_step he_step hd_bd he_bd hdiv_sum ⊢
          omega
      _ ≤ 8 * (1 + ops.length / L) := by omega

end Cslib.Algorithms.Lean.CircularQueueCache
