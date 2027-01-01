/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Contact
public import Mathlib.Data.Nat.Bitwise

/-!
# Refuting contact systems by counting ends

`refute` searches for contact points that cover the edges of a finite graph when the number of ends
of each path is limited, and returns `true` if there are none.
`ContactSystem.SearchInv.refute_eq_false` shows that it returns `false` for every subgraph of a
graph with a contact system.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

/-! ### Bit masks -/

/- The number of zero bits among the first `n` bits. -/
def zeros : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, c => (1 - c % 2) + zeros n (c / 2)

/- The number of one bits among the first `n` bits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, c => c % 2 + ones n (c / 2)

/- The mask whose one bits are the entries of a list. -/
def bits : List ℕ → ℕ
  | [] => 0
  | i :: l => 2 ^ i ||| bits l

/- The mask of the edges of a list with both ends in `K`. -/
def edgeMask (K : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: E => Nat.bit (decide (e.1 ∈ K) && decide (e.2 ∈ K)) (edgeMask K E)

/- The ways to cover the edge `e`, given the later edges `E`: a mask of the paths that end at a
contact point of `e`, and the mask of the edges in `E` between the paths that meet there. -/
def options (k : ℕ) (adj : ℕ → ℕ → Bool) (e : ℕ × ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (bits [e.1], edgeMask [e.1, e.2] E) :: (bits [e.2], edgeMask [e.1, e.2] E) ::
    (List.range k).flatMap fun x =>
      bif adj e.1 x && adj e.2 x then
        (bits [e.1, e.2], edgeMask [e.1, e.2, x] E) :: (bits [e.1, x], edgeMask [e.1, e.2, x] E) ::
          (bits [e.2, x], edgeMask [e.1, e.2, x] E) ::
          (List.range k).flatMap fun y =>
            bif decide (x < y) && adj e.1 y && adj e.2 y && adj x y then
              [(bits [e.1, e.2, x, y], edgeMask [e.1, e.2, x, y] E)]
            else []
      else []

/- The options of every edge of a list. -/
def optionTable (k : ℕ) (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | e :: E => options k adj e E :: optionTable k adj E

/- Search for a way to cover the edges that are not in the mask `cov` when path `i` has as many
ends left as `i` is a one bit of `c` and `d`. The result `true` means that there is none. -/
def refute (k : ℕ) : List (List (ℕ × ℕ)) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | o :: t, cov, c, d =>
    bif cov % 2 == 1 then refute k t (cov / 2) c d
    else
      Nat.blt (3 * (ones k c + ones k d)) (2 * zeros (t.length + 1) cov) ||
        o.all fun a => !((a.1 &&& (c ||| d)) == a.1) ||
          refute k t (cov / 2 ||| a.2) (c ^^^ (a.1 ^^^ (a.1 &&& d))) (d ^^^ (a.1 &&& d))

/- Every option covers at most three edges for every two ends that it spends. -/
def balanced (k : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | o :: t =>
    (o.all fun a => Nat.ble (2 * (ones t.length a.2 + 1)) (3 * ones k a.1)) && balanced k t

private theorem testBit_bits (l : List ℕ) (i : ℕ) : (bits l).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp [bits]
  | cons j l ih =>
    simp only [bits, Nat.testBit_or, ih, Nat.testBit_two_pow, List.mem_cons, Bool.decide_or]
    congr 1
    simp [eq_comm]

private theorem testBit_edgeMask (K : List ℕ) (E : List (ℕ × ℕ)) (i : ℕ) (e : ℕ × ℕ)
    (h : E[i]? = some e) : (edgeMask K E).testBit i = (decide (e.1 ∈ K) && decide (e.2 ∈ K)) := by
  induction E generalizing i with
  | nil => simp at h
  | cons e' E ih =>
    cases i with
    | zero =>
      obtain rfl : e' = e := by simpa using h
      simp [edgeMask]
    | succ i =>
      rw [edgeMask, Nat.testBit_bit_succ]
      exact ih i (by simpa using h)

private theorem zeros_le_zeros_or (n a b : ℕ) : zeros n a ≤ zeros n (a ||| b) + ones n b := by
  induction n generalizing a b with
  | zero => simp [zeros]
  | succ n ih =>
    have h := ih (a / 2) (b / 2)
    have h1 : (a ||| b) / 2 = a / 2 ||| b / 2 := by
      simp only [← Nat.shiftRight_one, Nat.shiftRight_or_distrib]
    have h2 : (a ||| b) % 2 = 1 → a % 2 = 1 ∨ b % 2 = 1 := by
      intro h
      have := Nat.testBit_or a b 0
      simp only [Nat.testBit_zero, h, decide_true] at this
      simpa using this.symm
    simp only [zeros, ones, h1]
    omega

private theorem ones_xor_add (n c d a : ℕ) (h : a &&& (c ||| d) = a) :
    ones n (c ^^^ (a ^^^ (a &&& d))) + ones n (d ^^^ (a &&& d)) + ones n a =
      ones n c + ones n d := by
  induction n generalizing a c d with
  | zero => simp [ones]
  | succ n ih =>
    have hb : ∀ i, (a.testBit i && (c.testBit i || d.testBit i)) = a.testBit i := fun i => by
      rw [← Nat.testBit_or, ← Nat.testBit_and, h]
    have h' := ih (c / 2) (d / 2) (a / 2) (by
      simp only [← Nat.shiftRight_one, ← Nat.shiftRight_or_distrib,
        ← Nat.shiftRight_and_distrib, h])
    have hx : ∀ x y : ℕ, (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := fun x y => by
      simp only [← Nat.shiftRight_one, Nat.shiftRight_xor_distrib]
    have hn : ∀ x y : ℕ, (x &&& y) / 2 = x / 2 &&& y / 2 := fun x y => by
      simp only [← Nat.shiftRight_one, Nat.shiftRight_and_distrib]
    have hm : ∀ x : ℕ, x % 2 = (x.testBit 0).toNat := fun x => by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    simp only [ones, hx, hn]
    have h0 : (c ^^^ (a ^^^ (a &&& d))) % 2 + (d ^^^ (a &&& d)) % 2 + a % 2 = c % 2 + d % 2 := by
      simp only [hm, Nat.testBit_xor, Nat.testBit_and]
      have := hb 0
      revert this
      cases a.testBit 0 <;> cases c.testBit 0 <;> cases d.testBit 0 <;> simp
    omega

/-! ### Soundness of the search -/

namespace ContactSystem

variable {V : Type*} {G : SimpleGraph V} (S : ContactSystem G)

open Classical in
/- The number of ends of path `i` of the family `f` that lie outside `U` on another path of the
first `k` paths of the family. -/
noncomputable def left (k : ℕ) (f : ℕ → V) (U : Set (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (if S.fst (f i) ∉ U ∧ S.Meets (f '' Set.Iio k) (f i) (S.fst (f i)) then 1 else 0) +
    (if S.snd (f i) ∉ U ∧ S.Meets (f '' Set.Iio k) (f i) (S.snd (f i)) then 1 else 0)

theorem left_empty (k : ℕ) (f : ℕ → V) (i : ℕ) :
    S.left k f ∅ i = S.endCount (f '' Set.Iio k) (f i) := by
  unfold left endCount
  split_ifs <;> simp_all

/- The invariant of the search: the uncovered edges have no contact point in `U`, and the masks
`c` and `d` bound the ends outside `U`. -/
structure SearchInv (k : ℕ) (f : ℕ → V) (E : List (ℕ × ℕ)) (U : Set (ℕ × ℕ)) (cov c d : ℕ) :
    Prop where
  fresh : ∀ i e, E[i]? = some e → cov.testBit i = false →
    ∀ p ∈ U, S.On (f e.1) p → ¬S.On (f e.2) p
  left_le : ∀ i < k, S.left k f U i ≤ (c.testBit i).toNat + (d.testBit i).toNat

variable {S} {k : ℕ} {f : ℕ → V} {E : List (ℕ × ℕ)} {U : Set (ℕ × ℕ)} {cov c d : ℕ}

private theorem SearchInv.tail {e : ℕ × ℕ} (h : S.SearchInv k f (e :: E) U cov c d) :
    S.SearchInv k f E U (cov / 2) c d where
  fresh i e' he hi := h.fresh (i + 1) e' (by simpa using he) (by rwa [Nat.testBit_succ])
  left_le := h.left_le

/- Spending the ends at a new contact point keeps the invariant. -/
private theorem SearchInv.step {e : ℕ × ℕ} (h : S.SearchInv k f (e :: E) U cov c d)
    (hE : ∀ e ∈ E, e.1 < k ∧ e.2 < k) {p : ℕ × ℕ} (hp : p ∉ U) {K l : List ℕ}
    (hK : ∀ i < k, S.On (f i) p → i ∈ K)
    (hl : ∀ i ∈ l, i < k ∧ (p = S.fst (f i) ∨ p = S.snd (f i)) ∧
      S.Meets (f '' Set.Iio k) (f i) p) :
    bits l &&& (c ||| d) = bits l ∧
      S.SearchInv k f E (insert p U) (cov / 2 ||| edgeMask K E)
        (c ^^^ (bits l ^^^ (bits l &&& d))) (d ^^^ (bits l &&& d)) := by
  have hdrop : ∀ i ∈ l, S.left k f (insert p U) i + 1 ≤ S.left k f U i := by
    intro i hi
    obtain ⟨-, hz, hm⟩ := hl i hi
    unfold left
    rcases hz with rfl | rfl
    · rw [ite_eq_right (c := S.fst (f i) ∉ insert (S.fst (f i)) U ∧ _) (by simp),
        ite_eq_left (c := S.fst (f i) ∉ U ∧ _) ⟨hp, hm⟩]
      split_ifs with h1 h2 <;> first | omega | exact absurd ⟨fun h => h1.1 (Or.inr h), h1.2⟩ h2
    · rw [ite_eq_right (c := S.snd (f i) ∉ insert (S.snd (f i)) U ∧ _) (by simp),
        ite_eq_left (c := S.snd (f i) ∉ U ∧ _) ⟨hp, hm⟩]
      split_ifs with h1 h2 <;> first | omega | exact absurd ⟨fun h => h1.1 (Or.inr h), h1.2⟩ h2
  have hmono : ∀ i, S.left k f (insert p U) i ≤ S.left k f U i := by
    intro i
    unfold left
    have h1 : ∀ z, z ∉ insert p U → z ∉ U := fun z hz h => hz (Or.inr h)
    have h2 := h1 (S.fst (f i))
    have h3 := h1 (S.snd (f i))
    split_ifs <;> first | omega | tauto
  have hafford : ∀ i ∈ l, c.testBit i = true ∨ d.testBit i = true := by
    intro i hi
    have h1 := hdrop i hi
    have h2 := h.left_le i (hl i hi).1
    by_contra! hn
    simp only [ne_eq, Bool.not_eq_true] at hn
    simp only [hn.1, hn.2, Bool.toNat_false] at h2
    omega
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, ⟨fun i e' he hi q hq h1 h2 => ?_, fun i hi => ?_⟩⟩
  · rw [Nat.testBit_and, Nat.testBit_or, testBit_bits]
    by_cases hi : i ∈ l
    · rcases hafford i hi with h | h <;> simp [hi, h]
    · simp [hi]
  · rw [Nat.testBit_or, Bool.or_eq_false_iff, testBit_edgeMask K E i e' he] at hi
    obtain ⟨hlt1, hlt2⟩ := hE e' (List.mem_of_getElem? he)
    rcases hq with rfl | hq
    · have := hi.2
      simp [hK _ hlt1 h1, hK _ hlt2 h2] at this
    · exact h.tail.fresh i e' he hi.1 q hq h1 h2
  · have h1 := h.left_le i hi
    simp only [Nat.testBit_xor, Nat.testBit_and, testBit_bits]
    by_cases hil : i ∈ l
    · have h2 := hdrop i hil
      have h3 := hafford i hil
      generalize c.testBit i = x, d.testBit i = y at h1 h3 ⊢
      cases x <;> cases y <;> simp [hil] at h1 h3 ⊢ <;> omega
    · have h2 := hmono i
      simp only [hil, decide_false, Bool.false_and, Bool.xor_false]
      omega

/- An uncovered edge can be covered by one of its options. -/
private theorem SearchInv.exists_option {e : ℕ × ℕ} (h : S.SearchInv k f (e :: E) U cov c d)
    (hcov : cov.testBit 0 = false) {adj : ℕ → ℕ → Bool}
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i < k, ∀ j < k, G.Adj (f i) (f j) → adj i j = true)
    (hE : ∀ e' ∈ e :: E, e'.1 < k ∧ e'.2 < k ∧ G.Adj (f e'.1) (f e'.2)) :
    ∃ a ∈ options k adj e E, a.1 &&& (c ||| d) = a.1 ∧ ∃ U',
      S.SearchInv k f E U' (cov / 2 ||| a.2) (c ^^^ (a.1 ^^^ (a.1 &&& d))) (d ^^^ (a.1 &&& d)) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hab⟩ := hE _ List.mem_cons_self
  dsimp only at ha hb hab
  obtain ⟨p, hpa, hpb⟩ := (S.adj_iff hab.ne).mp hab
  have hp : p ∉ U := fun hp => h.fresh 0 (a, b) rfl hcov p hp hpa hpb
  have hE' : ∀ e ∈ E, e.1 < k ∧ e.2 < k := fun e he =>
    ⟨(hE e (List.mem_cons_of_mem _ he)).1, (hE e (List.mem_cons_of_mem _ he)).2.1⟩
  have hne : a ≠ b := fun h => hab.ne (h ▸ rfl)
  have hfne : ∀ {i j}, i < k → j < k → i ≠ j → f i ≠ f j :=
    fun hi hj hij h => hij (hinj _ hi _ hj h)
  have hadj' : ∀ {i j}, i < k → j < k → i ≠ j → S.On (f i) p → S.On (f j) p → adj i j = true :=
    fun hi hj hij h1 h2 => hadj _ hi _ hj ((S.adj_iff (hfne hi hj hij)).mpr ⟨p, h1, h2⟩)
  have hmeet : ∀ {i j}, i < k → j < k → i ≠ j → S.On (f j) p →
      S.Meets (f '' Set.Iio k) (f i) p := fun hi hj hij h2 =>
    ⟨f _, ⟨_, hj, rfl⟩, hfne hj hi hij.symm, h2⟩
  have two : ∀ {i j}, i < k → j < k → i ≠ j → S.On (f i) p → S.On (f j) p →
      (p = S.fst (f i) ∨ p = S.snd (f i)) ∨ (p = S.fst (f j) ∨ p = S.snd (f j)) :=
    fun hi hj hij h1 h2 => S.two (hfne hi hj hij) h1 h2
  by_cases hx : ∃ x < k, x ≠ a ∧ x ≠ b ∧ S.On (f x) p
  · obtain ⟨x, hx, hxa, hxb, hpx⟩ := hx
    by_cases hy : ∃ y < k, y ≠ a ∧ y ≠ b ∧ y ≠ x ∧ S.On (f y) p
    · -- four paths meet at `p`
      obtain ⟨y, hy, hya, hyb, hyx, hpy⟩ := hy
      have main : ∀ x y, x < k → y < k → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x < y → S.On (f x) p →
          S.On (f y) p → ∃ a_1 ∈ options k adj (a, b) E, a_1.1 &&& (c ||| d) = a_1.1 ∧ ∃ U',
            S.SearchInv k f E U' (cov / 2 ||| a_1.2) (c ^^^ (a_1.1 ^^^ (a_1.1 &&& d)))
              (d ^^^ (a_1.1 &&& d)) := by
        intro x y hx hy hxa hxb hya hyb hxy hpx hpy
        have four : ∀ i ∈ [a, b, x, y], i < k ∧ (p = S.fst (f i) ∨ p = S.snd (f i)) ∧
            S.Meets (f '' Set.Iio k) (f i) p := by
          have hyx := hxy.ne'
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact ⟨ha, S.four (b := f b) (c := f x) (d := f y) (by
              simp [hfne ha hb hne, hfne ha hx hxa.symm, hfne ha hy hya.symm, hfne hb hx hxb.symm,
                hfne hb hy hyb.symm, hfne hx hy hxy.ne]) hpa hpb hpx hpy, hmeet ha hb hne hpb⟩
          · exact ⟨hb, S.four (b := f a) (c := f x) (d := f y) (by
              simp [hfne hb ha hne.symm, hfne ha hx hxa.symm, hfne ha hy hya.symm,
                hfne hb hx hxb.symm, hfne hb hy hyb.symm, hfne hx hy hxy.ne]) hpb hpa hpx hpy,
              hmeet hb ha hne.symm hpa⟩
          · exact ⟨hx, S.four (b := f a) (c := f b) (d := f y) (by
              simp [hfne ha hb hne, hfne hx ha hxa, hfne ha hy hya.symm, hfne hx hb hxb,
                hfne hb hy hyb.symm, hfne hx hy hxy.ne]) hpx hpa hpb hpy, hmeet hx ha hxa hpa⟩
          · exact ⟨hy, S.four (b := f a) (c := f b) (d := f x) (by
              simp [hfne ha hb hne, hfne ha hx hxa.symm, hfne hy ha hya, hfne hb hx hxb.symm,
                hfne hy hb hyb, hfne hy hx hyx]) hpy hpa hpb hpx, hmeet hy ha hya hpa⟩
        have hK : ∀ i < k, S.On (f i) p → i ∈ [a, b, x, y] := by
          intro i hi hpi
          by_contra hn
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
          exact S.five (a := f a) (b := f b) (c := f x) (d := f y) (by
            simp [hfne ha hb hne, hfne ha hx hxa.symm, hfne ha hy hya.symm, hfne hb hx hxb.symm,
              hfne hb hy hyb.symm, hfne hx hy hxy.ne, hfne ha hi (Ne.symm hn.1),
              hfne hb hi (Ne.symm hn.2.1), hfne hx hi (Ne.symm hn.2.2.1),
              hfne hy hi (Ne.symm hn.2.2.2)]) hpa hpb hpx hpy hpi
        obtain ⟨h1, h2⟩ := h.step hE' hp hK four
        refine ⟨(bits [a, b, x, y], edgeMask [a, b, x, y] E), ?_, h1, _, h2⟩
        simp only [options, List.mem_cons, List.mem_flatMap, List.mem_range]
        refine Or.inr (Or.inr ⟨x, hx, ?_⟩)
        rw [hadj' ha hx hxa.symm hpa hpx, hadj' hb hx hxb.symm hpb hpx]
        simp only [Bool.and_self, Bool.cond_true, List.mem_cons, List.mem_flatMap, List.mem_range]
        refine Or.inr (Or.inr (Or.inr ⟨y, hy, ?_⟩))
        rw [hadj' ha hy hya.symm hpa hpy, hadj' hb hy hyb.symm hpb hpy, hadj' hx hy hxy.ne hpx hpy]
        simp [hxy]
      rcases lt_or_gt_of_ne hyx with hlt | hlt
      · exact main y x hy hx hya hyb hxa hxb hlt hpy hpx
      · exact main x y hx hy hxa hxb hya hyb hlt hpx hpy
    · -- three paths meet at `p`
      have hK : ∀ i < k, S.On (f i) p → i ∈ [a, b, x] := by
        intro i hi hpi
        by_contra hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        exact hy ⟨i, hi, hn.1, hn.2.1, hn.2.2, hpi⟩
      have hmem : ∀ l, l = [a, b] ∨ l = [a, x] ∨ l = [b, x] →
          (bits l, edgeMask [a, b, x] E) ∈ options k adj (a, b) E := by
        intro l hl
        simp only [options, List.mem_cons, List.mem_flatMap, List.mem_range]
        refine Or.inr (Or.inr ⟨x, hx, ?_⟩)
        rw [hadj' ha hx hxa.symm hpa hpx, hadj' hb hx hxb.symm hpb hpx]
        rcases hl with rfl | rfl | rfl <;> simp
      have main : ∀ l, l = [a, b] ∨ l = [a, x] ∨ l = [b, x] →
          (∀ i ∈ l, p = S.fst (f i) ∨ p = S.snd (f i)) →
          ∃ a_1 ∈ options k adj (a, b) E, a_1.1 &&& (c ||| d) = a_1.1 ∧ ∃ U',
            S.SearchInv k f E U' (cov / 2 ||| a_1.2) (c ^^^ (a_1.1 ^^^ (a_1.1 &&& d)))
              (d ^^^ (a_1.1 &&& d)) := by
        intro l hl hend
        obtain ⟨h1, h2⟩ := h.step hE' hp hK (l := l) (by
          intro i hi
          refine ⟨?_, hend i hi, ?_⟩
          · rcases hl with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hi <;> rcases hi with rfl | rfl <;> assumption
          · have : i = a ∨ i = b ∨ i = x := by
              rcases hl with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil,
                or_false] at hi <;> tauto
            rcases this with rfl | rfl | rfl
            · exact hmeet ha hb hne hpb
            · exact hmeet hb ha hne.symm hpa
            · exact hmeet hx ha hxa hpa)
        exact ⟨_, hmem l hl, h1, _, h2⟩
      rcases two ha hb hne hpa hpb with h1 | h1
      · rcases two hb hx hxb.symm hpb hpx with h2 | h2
        · exact main _ (Or.inl rfl) (by simp [h1, h2])
        · exact main _ (Or.inr (Or.inl rfl)) (by simp [h1, h2])
      · rcases two ha hx hxa.symm hpa hpx with h2 | h2
        · exact main _ (Or.inl rfl) (by simp [h1, h2])
        · exact main _ (Or.inr (Or.inr rfl)) (by simp [h1, h2])
  · -- only two paths meet at `p`
    have hK : ∀ i < k, S.On (f i) p → i ∈ [a, b] := by
      intro i hi hpi
      by_contra hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact hx ⟨i, hi, hn.1, hn.2, hpi⟩
    rcases two ha hb hne hpa hpb with h1 | h1
    · obtain ⟨h2, h3⟩ := h.step hE' hp hK (l := [a]) (by
        simpa using ⟨ha, h1, hmeet ha hb hne hpb⟩)
      exact ⟨(bits [a], edgeMask [a, b] E), by simp [options], h2, _, h3⟩
    · obtain ⟨h2, h3⟩ := h.step hE' hp hK (l := [b]) (by
        simpa using ⟨hb, h1, hmeet hb ha hne.symm hpa⟩)
      exact ⟨(bits [b], edgeMask [a, b] E), by simp [options], h2, _, h3⟩

private theorem length_optionTable (adj : ℕ → ℕ → Bool) (E : List (ℕ × ℕ)) :
    (optionTable k adj E).length = E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [optionTable, ih]

/- There are at most three uncovered edges for every two ends that are left. -/
private theorem SearchInv.two_mul_zeros_le {adj : ℕ → ℕ → Bool}
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i < k, ∀ j < k, G.Adj (f i) (f j) → adj i j = true)
    (hE : ∀ e' ∈ E, e'.1 < k ∧ e'.2 < k ∧ G.Adj (f e'.1) (f e'.2))
    (hbal : balanced k (optionTable k adj E) = true) (h : S.SearchInv k f E U cov c d) :
    2 * zeros E.length cov ≤ 3 * (ones k c + ones k d) := by
  induction E generalizing U cov c d with
  | nil => simp [zeros]
  | cons e E ih =>
    have hE' : ∀ e' ∈ E, e'.1 < k ∧ e'.2 < k ∧ G.Adj (f e'.1) (f e'.2) := fun e' he =>
      hE e' (List.mem_cons_of_mem _ he)
    simp only [optionTable, balanced, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq,
      length_optionTable] at hbal
    simp only [List.length_cons, zeros]
    cases hcov : cov.testBit 0 with
    | true =>
      have := ih hE' hbal.2 h.tail
      simp only [Nat.testBit_zero, decide_eq_true_eq] at hcov
      omega
    | false =>
      obtain ⟨a, ha, hle, U', h'⟩ := h.exists_option hcov hinj hadj hE
      have h1 := ih hE' hbal.2 h'
      have h2 := zeros_le_zeros_or E.length (cov / 2) a.2
      have h3 := hbal.1 a ha
      have h4 := ones_xor_add k c d a.1 hle
      omega

/- The search finds a way to cover the edges of every subgraph of a graph with a contact
system. -/
theorem SearchInv.refute_eq_false {adj : ℕ → ℕ → Bool}
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i < k, ∀ j < k, G.Adj (f i) (f j) → adj i j = true)
    (hE : ∀ e' ∈ E, e'.1 < k ∧ e'.2 < k ∧ G.Adj (f e'.1) (f e'.2))
    (hbal : balanced k (optionTable k adj E) = true) (h : S.SearchInv k f E U cov c d) :
    refute k (optionTable k adj E) cov c d = false := by
  induction E generalizing U cov c d with
  | nil => rfl
  | cons e E ih =>
    have hE' : ∀ e' ∈ E, e'.1 < k ∧ e'.2 < k ∧ G.Adj (f e'.1) (f e'.2) := fun e' he =>
      hE e' (List.mem_cons_of_mem _ he)
    have hbal' := hbal
    simp only [optionTable, balanced, Bool.and_eq_true] at hbal'
    simp only [optionTable, refute]
    cases hcov : cov.testBit 0 with
    | true =>
      simp only [Nat.testBit_zero, decide_eq_true_eq] at hcov
      simp only [hcov, beq_self_eq_true, Bool.cond_true]
      exact ih hE' hbal'.2 h.tail
    | false =>
      have hz := h.two_mul_zeros_le hinj hadj hE hbal
      obtain ⟨a, ha, hle, U', h'⟩ := h.exists_option hcov hinj hadj hE
      have h1 := ih hE' hbal'.2 h'
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hcov
      have hb : (cov % 2 == 1) = false := by simpa using hcov
      rw [hb, Bool.cond_false, Bool.or_eq_false_iff]
      constructor
      · rw [length_optionTable, ← Bool.not_eq_true, Nat.blt_eq, not_lt]
        simpa using hz
      · rw [List.all_eq_false]
        exact ⟨a, ha, by simp [hle, h1]⟩

end ContactSystem

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
