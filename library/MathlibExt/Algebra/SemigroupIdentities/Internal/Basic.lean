/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Defs
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Values of words and identities of semigroups

Lemmas on the value of a word, on identities in few letters that pass from one semigroup to another,
and on the identities of the opposite semigroup.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The value of the empty word is `1`.
@[simp] theorem ev_nil (x : ℕ → S) : ev x [] = 1 := rfl

-- The value of `i :: w` is the value of the letter `i` times the value of `w`.
@[simp] theorem ev_cons (x : ℕ → S) (i : ℕ) (w : List ℕ) :
    ev x (i :: w) = (x i : WithOne S) * ev x w := by
  simp [ev]

-- The value of `u ++ v` is the value of `u` times the value of `v`.
@[simp] theorem ev_append (x : ℕ → S) (u v : List ℕ) : ev x (u ++ v) = ev x u * ev x v := by
  simp [ev]

-- The value of the word with `n` letters `i` is the `n`-th power of the value of `i`.
@[simp] theorem ev_replicate (x : ℕ → S) (n i : ℕ) :
    ev x (List.replicate n i) = (x i : WithOne S) ^ n := by
  simp [ev]

-- Assignments that agree on the letters of `w` give `w` the same value.
theorem ev_congr {x y : ℕ → S} {w : List ℕ} (h : ∀ i ∈ w, x i = y i) : ev x w = ev y w := by
  unfold ev
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i hi]

-- The product of an element of `S` and an element of `WithOne S` lies in `S`.
theorem exists_coe_mul (a : S) (y : WithOne S) : ∃ s : S, (a : WithOne S) * y = s := by
  induction y using WithOne.cases_on with
  | one => exact ⟨a, mul_one _⟩
  | coe b => exact ⟨a * b, rfl⟩

-- The product of an element of `WithOne S` and an element of `S` lies in `S`.
theorem exists_mul_coe (y : WithOne S) (a : S) : ∃ s : S, y * (a : WithOne S) = s := by
  induction y using WithOne.cases_on with
  | one => exact ⟨a, one_mul _⟩
  | coe b => exact ⟨b * a, rfl⟩

-- The value of a nonempty word lies in `S`.
theorem exists_ev_eq (x : ℕ → S) {w : List ℕ} (hw : w ≠ []) : ∃ s : S, ev x w = s := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w => rw [ev_cons]; exact exists_coe_mul _ _

-- If `z * x i = z` for all letters `i` of `w`, then `z` times the value of `w` is `z`.
theorem mul_ev_of_forall {z : S} {x : ℕ → S} {w : List ℕ} (hw : ∀ i ∈ w, z * x i = z) :
    (z : WithOne S) * ev x w = z := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [ev_cons, ← mul_assoc, ← WithOne.coe_mul, hw i List.mem_cons_self,
      ih fun j hj => hw j (List.mem_cons_of_mem _ hj)]

-- If `x i * z = z` for all letters `i` of `w`, then the value of `w` times `z` is `z`.
theorem ev_mul_of_forall {z : S} {x : ℕ → S} {w : List ℕ} (hw : ∀ i ∈ w, x i * z = z) :
    ev x w * (z : WithOne S) = z := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [ev_cons, mul_assoc, ih fun j hj => hw j (List.mem_cons_of_mem _ hj), ← WithOne.coe_mul,
      hw i List.mem_cons_self]

-- If `a * f = a` and all letters of `w` have the value `f`, then `a` times the value of `w` is `a`.
theorem mul_ev_eq {a f : S} (haf : a * f = a) {x : ℕ → S} {w : List ℕ} (hw : ∀ i ∈ w, x i = f) :
    (a : WithOne S) * ev x w = a :=
  mul_ev_of_forall fun i hi => by rw [hw i hi, haf]

-- A nonempty word whose letters all have the idempotent value `e` has the value `e`.
theorem ev_of_idem {e : S} (he : e * e = e) {x : ℕ → S} {w : List ℕ} (hw : w ≠ [])
    (hx : ∀ i ∈ w, x i = e) : ev x w = e := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w =>
    rw [ev_cons, hx i List.mem_cons_self]
    exact mul_ev_eq he fun j hj => hx j (List.mem_cons_of_mem _ hj)

-- A word whose letters all have the idempotent value `e` has the value `1` or `e`.
theorem ev_eq_one_or {e : S} (he : e * e = e) {x : ℕ → S} {w : List ℕ} (hx : ∀ i ∈ w, x i = e) :
    ev x w = 1 ∨ ev x w = e := by
  by_cases hw : w = []
  · exact Or.inl (by rw [hw, ev_nil])
  · exact Or.inr (ev_of_idem he hw hx)

/-! ### Values in a monoid -/

section Value

variable {α : Type}

-- The product of the values `z i` of the letters of `w`, followed by the element `o`.
def value (o : S) (z : α → S) (w : List α) : S := w.foldr (fun i r => z i * r) o

-- The element `value o z (i :: w)` is `z i` times `value o z w`.
theorem value_cons (o : S) (z : α → S) (i : α) (w : List α) :
    value o z (i :: w) = z i * value o z w := rfl

-- If `o` is a unit, then `value o z (u ++ v)` is `value o z u` times `value o z v`.
theorem value_append {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a) (z : α → S) (u v : List α) :
    value o z (u ++ v) = value o z u * value o z v := by
  induction u with
  | nil => exact (ho _).1.symm
  | cons i u ih => rw [List.cons_append, value_cons, value_cons, ih, mul_assoc]

-- The value of `w` in `WithOne S`, multiplied by `o` on the right, is `value o z w`.
theorem ev_mul_unit_eq_value (o : S) (z : ℕ → S) (w : List ℕ) :
    ev z w * (o : WithOne S) = value o z w := by
  induction w with
  | nil => simp [value]
  | cons i w ih => rw [ev_cons, mul_assoc, ih, value_cons, WithOne.coe_mul]

-- Let `o` be a unit. If `z` gives the value `o` to all letters without the property `p` and agrees
-- with `z'` on all others, then `value o z w` is the value at `z'` of the word that keeps only the
-- letters of `w` with the property `p`.
theorem value_filter {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a) {z z' : α → S} {p : α → Bool}
    (hp : ∀ i, p i = false → z i = o) (hz : ∀ i, p i = true → z i = z' i) (w : List α) :
    value o z w = value o z' (w.filter p) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases hi : p i with
    | true => rw [List.filter_cons_of_pos hi, value_cons, value_cons, ih, hz i hi]
    | false => rw [List.filter_cons_of_neg (by simp [hi]), value_cons, hp i hi, (ho _).1, ih]

end Value

/-! ### Repeated letters -/

-- A word in which `i` occurs at least twice has the form `A i B i C`.
theorem exists_append_of_two_le_count {i : ℕ} {w : List ℕ} (h : 2 ≤ w.count i) :
    ∃ A B C, w = A ++ i :: B ++ i :: C := by
  obtain ⟨A, E, rfl, hA⟩ :=
    List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega : 0 < w.count i))
  have h1 : i ∈ E := by
    by_contra hE
    simp [List.count_append, List.count_eq_zero.2 hA, List.count_eq_zero.2 hE] at h
  obtain ⟨B, C, rfl⟩ := List.append_of_mem h1
  exact ⟨A, B, C, by simp⟩

/-! ### Identities -/

-- If `S` satisfies `u = v`, then it satisfies `v = u`.
theorem Sat.symm {u v : List ℕ} (h : Sat S u v) : Sat S v u := fun x => (h x).symm

-- One side of an identity of a nonempty semigroup is empty if and only if the other one is.
theorem Sat.nil_iff [Nonempty S] {u v : List ℕ} (h : Sat S u v) : u = [] ↔ v = [] := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have key : ∀ {u v : List ℕ}, Sat S u v → u = [] → v = [] := by
    rintro _ v h rfl
    by_contra hv
    obtain ⟨r, hr⟩ := exists_ev_eq (fun _ => s) hv
    exact WithOne.one_ne_coe ((h fun _ => s).trans hr)
  exact ⟨key h, key (Sat.symm h)⟩

-- If `S` satisfies `u = v` and `v = w`, then it satisfies `u = w`.
theorem Sat.trans {u v w : List ℕ} (h : Sat S u v) (h' : Sat S v w) : Sat S u w :=
  fun x => (h x).trans (h' x)

-- If `T` satisfies the identities of `S` in the letters `0, …, N - 1`, then every such identity
-- `u = v` of `S` holds in `T`.
theorem Follows.sat {N : ℕ} (hT : Follows N S T) {u v : List ℕ} (h : Sat S u v)
    (hu : ∀ i ∈ u, i < N) (hv : ∀ i ∈ v, i < N) : Sat T u v := hT u v hu hv h

-- If `T` satisfies the identities of `S` in `N` letters, then also those in `M ≤ N` letters.
theorem Follows.mono {M N : ℕ} (hMN : M ≤ N) (h : Follows N S T) : Follows M S T :=
  fun u v hu hv => h u v (fun i hi => (hu i hi).trans_le hMN) fun i hi => (hv i hi).trans_le hMN

-- `S` satisfies its own identities in `N` letters.
theorem Follows.refl (N : ℕ) (S : Type) [Semigroup S] : Follows N S S := fun _ _ _ _ h => h

-- If `T` satisfies the identities of `S` in `N` letters, then it satisfies each identity of `S`
-- whose letters lie in a list of length at most `N`.
theorem Follows.sat_of_letters {N : ℕ} (h : Follows N S T) {u v : List ℕ} (l : List ℕ)
    (hl : l.length ≤ N) (hu : ∀ i ∈ u, i ∈ l) (hv : ∀ i ∈ v, i ∈ l) (huv : Sat S u v) :
    Sat T u v := by
  classical
  have key : ∀ (R : Type) [Semigroup R] (x : ℕ → R) (w : List ℕ), (∀ i ∈ w, i ∈ l) →
      ev (fun j => x (l.getD j 0)) (w.map fun i => l.idxOf i) = ev x w := by
    intro R _ x w hw
    unfold ev
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp [List.getElem?_idxOf (hw i hi)]
  have hS : Sat S (u.map fun i => l.idxOf i) (v.map fun i => l.idxOf i) := by
    intro y
    by_cases hS : Nonempty S
    · have := huv fun i => y (l.idxOf i)
      unfold ev at this ⊢
      simpa [List.map_map, Function.comp_def] using this
    · exact absurd ⟨y 0⟩ hS
  intro x
  have h1 := h _ _ (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.idxOf_lt_length_of_mem (hu j hj)).trans_le hl) (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.idxOf_lt_length_of_mem (hv j hj)).trans_le hl) hS (fun j => x (l.getD j 0))
  rwa [key T x u hu, key T x v hv] at h1

-- The value of `w` at `f ∘ x` is the image of its value at `x` under the extension of the
-- homomorphism `f` to `WithOne S`.
theorem ev_mulHom (f : S →ₙ* T) (x : ℕ → S) (w : List ℕ) :
    ev (fun i => f (x i)) w = WithOne.mapMulHom f (ev x w) :=
  List.prod_map_hom w (fun i => (x i : WithOne S)) (WithOne.mapMulHom f)

-- For nonempty `T` (given `d : T`), each element `a` of `WithOne T` is the value of some word
-- without letters other than `k`, at every assignment that gives `k` a suitable value in `T`.
theorem exists_slot (a : WithOne T) (d : T) (k : ℕ) :
    ∃ (Y : List ℕ) (b : T), (∀ i ∈ Y, i = k) ∧ ∀ t : ℕ → T, t k = b → ev t Y = a := by
  induction a using WithOne.cases_on with
  | one => exact ⟨[], d, by simp, by simp⟩
  | coe a => exact ⟨[k], a, by simp, fun t ht => by simp [ht]⟩

-- Let `T` satisfy the identities of `S` in the letters `0`, `1`, `2`. Let `f A B` and `g A B` be
-- words in these letters whenever `A` and `B` are, and let `f A B = g A B` hold in `S` for all
-- words `A`, `B`. Then for all `x` in `T` and `a`, `b` in `WithOne T` there are words `A`, `B` and
-- an assignment in `T` that gives `0` the value `x`, `A` the value `a` and `B` the value `b`, and
-- at which `f A B` and `g A B` have the same value.
theorem Follows.sat_slots (hT : Follows 3 S T) (f g : List ℕ → List ℕ → List ℕ)
    (hf : ∀ A B, (∀ i ∈ A, i < 3) → (∀ i ∈ B, i < 3) → ∀ i ∈ f A B, i < 3)
    (hg : ∀ A B, (∀ i ∈ A, i < 3) → (∀ i ∈ B, i < 3) → ∀ i ∈ g A B, i < 3)
    (hS : ∀ A B, Sat S (f A B) (g A B)) (x : T) (a b : WithOne T) :
    ∃ (t : ℕ → T) (A B : List ℕ), t 0 = x ∧ ev t A = a ∧ ev t B = b ∧
      ev t (f A B) = ev t (g A B) := by
  obtain ⟨A, c, hA, hc⟩ := exists_slot a x 1
  obtain ⟨B, d, hB, hd⟩ := exists_slot b x 2
  have hA' : ∀ i ∈ A, i < 3 := fun i hi => by rw [hA i hi]; omega
  have hB' : ∀ i ∈ B, i < 3 := fun i hi => by rw [hB i hi]; omega
  exact ⟨fun i => match i with | 0 => x | 1 => c | _ => d, A, B, rfl, hc _ rfl, hd _ rfl,
    Follows.sat hT (hS A B) (hf A B hA' hB') (hg A B hA' hB') _⟩

-- Let `T` satisfy the identities of `S` in the letters `0, …, 3`. Let all letters of `f A B` and
-- `g A B` be `0`, `1` or letters of `A` or `B`, and let `f A B = g A B` hold in `S` for all words
-- `A`, `B`. Then for all `x`, `y` in `T` and `a`, `b` in `WithOne T` there are words `A`, `B` and
-- an assignment in `T` that gives `0`, `1` the values `x`, `y`, `A` the value `a` and `B` the value
-- `b`, and at which `f A B` and `g A B` have the same value.
theorem Follows.sat_slots₂ (hT : Follows 4 S T) (f g : List ℕ → List ℕ → List ℕ)
    (hf : ∀ A B, ∀ i ∈ f A B, i = 0 ∨ i = 1 ∨ i ∈ A ∨ i ∈ B)
    (hg : ∀ A B, ∀ i ∈ g A B, i = 0 ∨ i = 1 ∨ i ∈ A ∨ i ∈ B)
    (hS : ∀ A B, Sat S (f A B) (g A B)) (x y : T) (a b : WithOne T) :
    ∃ (t : ℕ → T) (A B : List ℕ), t 0 = x ∧ t 1 = y ∧ ev t A = a ∧ ev t B = b ∧
      ev t (f A B) = ev t (g A B) := by
  obtain ⟨A, c, hA, hc⟩ := exists_slot a x 2
  obtain ⟨B, d, hB, hd⟩ := exists_slot b x 3
  have hl : ∀ i, i = 0 ∨ i = 1 ∨ i ∈ A ∨ i ∈ B → i < 4 := by
    rintro i (rfl | rfl | hi | hi)
    · omega
    · omega
    · rw [hA i hi]; omega
    · rw [hB i hi]; omega
  exact ⟨fun i => match i with | 0 => x | 1 => y | 2 => c | _ => d, A, B, rfl, rfl, hc _ rfl,
    hd _ rfl,
    Follows.sat hT (hS A B) (fun i hi => hl i (hf A B i hi)) (fun i hi => hl i (hg A B i hi)) _⟩

-- Let `T` satisfy the identities of `S` in the letters `0, …, 4`. Let all letters of `f A B` and
-- `g A B` be `0`, `1`, `2` or letters of `A` or `B`, and let `f A B = g A B` hold in `S` for all
-- words `A`, `B`. Then for all `x`, `y`, `z` in `T` and `a`, `b` in `WithOne T` there are words
-- `A`, `B` and an assignment in `T` that gives `0`, `1`, `2` the values `x`, `y`, `z`, `A` the
-- value `a` and `B` the value `b`, and at which `f A B` and `g A B` have the same value.
theorem Follows.sat_slots₃ (hT : Follows 5 S T) (f g : List ℕ → List ℕ → List ℕ)
    (hf : ∀ A B, ∀ i ∈ f A B, i = 0 ∨ i = 1 ∨ i = 2 ∨ i ∈ A ∨ i ∈ B)
    (hg : ∀ A B, ∀ i ∈ g A B, i = 0 ∨ i = 1 ∨ i = 2 ∨ i ∈ A ∨ i ∈ B)
    (hS : ∀ A B, Sat S (f A B) (g A B)) (x y z : T) (a b : WithOne T) :
    ∃ (t : ℕ → T) (A B : List ℕ), t 0 = x ∧ t 1 = y ∧ t 2 = z ∧ ev t A = a ∧ ev t B = b ∧
      ev t (f A B) = ev t (g A B) := by
  obtain ⟨A, c, hA, hc⟩ := exists_slot a x 3
  obtain ⟨B, d, hB, hd⟩ := exists_slot b x 4
  have hl : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i ∈ A ∨ i ∈ B → i < 5 := by
    rintro i (rfl | rfl | rfl | hi | hi)
    · omega
    · omega
    · omega
    · rw [hA i hi]; omega
    · rw [hB i hi]; omega
  exact ⟨fun i => match i with | 0 => x | 1 => y | 2 => z | 3 => c | _ => d, A, B, rfl, rfl, rfl,
    hc _ rfl, hd _ rfl,
    Follows.sat hT (hS A B) (fun i hi => hl i (hf A B i hi)) (fun i hi => hl i (hg A B i hi)) _⟩

-- Isomorphic semigroups satisfy the same identities.
theorem sat_iff_of_mulEquiv (e : S ≃* T) (u v : List ℕ) : Sat S u v ↔ Sat T u v := by
  constructor
  · intro h y
    have := congrArg (WithOne.mapMulHom e.toMulHom) (h fun i => e.symm (y i))
    rw [← ev_mulHom, ← ev_mulHom] at this
    simpa using this
  · intro h y
    have := congrArg (WithOne.mapMulHom e.symm.toMulHom) (h fun i => e (y i))
    rw [← ev_mulHom, ← ev_mulHom] at this
    simpa using this

private theorem FewLetterBased.of_sat_iff (h : ∀ u v, Sat S u v ↔ Sat T u v)
    (hS : FewLetterBased S) : FewLetterBased T := by
  obtain ⟨N, hN⟩ := hS
  exact ⟨N, fun R _ hR u v huv =>
    hN R (fun u v hu hv h' => hR u v hu hv ((h u v).1 h')) u v ((h u v).2 huv)⟩

-- A semigroup that is isomorphic to one with a basis of identities in few letters also has such a
-- basis.
theorem FewLetterBased.of_mulEquiv (e : S ≃* T) (hS : FewLetterBased S) : FewLetterBased T :=
  FewLetterBased.of_sat_iff (sat_iff_of_mulEquiv e) hS

-- The homomorphism from `WithOne Sᵐᵒᵖ` to the opposite of `WithOne S` that is the identity on the
-- elements of `S`.
def opHom (S : Type) [Semigroup S] : WithOne Sᵐᵒᵖ →* (WithOne S)ᵐᵒᵖ :=
  WithOne.lift ⟨fun a => MulOpposite.op (a.unop : WithOne S), fun _ _ => rfl⟩

-- The homomorphism `opHom S` sends an element of `Sᵐᵒᵖ` to the same element of `S`, as an element
-- of the opposite of `WithOne S`.
theorem opHom_coe (a : Sᵐᵒᵖ) :
    opHom S (a : WithOne Sᵐᵒᵖ) = MulOpposite.op (a.unop : WithOne S) := rfl

-- The homomorphism `opHom S` is injective.
theorem opHom_injective : Function.Injective (opHom S) := by
  intro a b hab
  induction a using WithOne.cases_on with
  | one =>
    induction b using WithOne.cases_on with
    | one => rfl
    | coe b =>
      rw [map_one, opHom_coe] at hab
      exact absurd (congrArg MulOpposite.unop hab) WithOne.one_ne_coe
  | coe a =>
    induction b using WithOne.cases_on with
    | one =>
      rw [map_one, opHom_coe] at hab
      exact absurd (congrArg MulOpposite.unop hab) WithOne.coe_ne_one
    | coe b =>
      rw [opHom_coe, opHom_coe] at hab
      have h := WithOne.coe_injective (congrArg MulOpposite.unop hab)
      rw [MulOpposite.unop_injective h]

-- The homomorphism `opHom S` sends the value of `w` in `Sᵐᵒᵖ` to the value of the reversed word in
-- `S`.
theorem opHom_ev (x : ℕ → S) (w : List ℕ) :
    opHom S (ev (fun i => MulOpposite.op (x i)) w) = MulOpposite.op (ev x w.reverse) := by
  apply MulOpposite.unop_injective
  rw [ev, unop_map_list_prod, List.map_map, MulOpposite.unop_op, ev, List.map_reverse]
  rfl

-- `Sᵐᵒᵖ` satisfies `u = v` if and only if `S` satisfies the identity between the reversed words.
theorem sat_mulOpposite_iff (u v : List ℕ) :
    Sat Sᵐᵒᵖ u v ↔ Sat S u.reverse v.reverse := by
  constructor
  · intro h x
    have := congrArg (opHom S) (h fun i => MulOpposite.op (x i))
    rw [opHom_ev, opHom_ev] at this
    exact MulOpposite.op_injective this
  · intro h x
    apply opHom_injective
    have h1 := opHom_ev (fun i => (x i).unop) u
    have h2 := opHom_ev (fun i => (x i).unop) v
    simp only [MulOpposite.op_unop] at h1 h2
    rw [h1, h2, h]

private theorem follows_mulOpposite {N : ℕ} (h : Follows N S T) : Follows N Sᵐᵒᵖ Tᵐᵒᵖ := by
  intro u v hu hv huv
  rw [sat_mulOpposite_iff] at huv ⊢
  exact h _ _ (fun i hi => hu i (List.mem_reverse.1 hi)) (fun i hi => hv i (List.mem_reverse.1 hi))
    huv

-- If the opposite of `S` has a basis of identities in few letters, then so has `S`.
theorem FewLetterBased.of_mulOpposite (hS : FewLetterBased Sᵐᵒᵖ) : FewLetterBased S := by
  obtain ⟨N, hN⟩ := hS
  refine ⟨N, fun R _ hR u v huv => ?_⟩
  have := hN Rᵐᵒᵖ (follows_mulOpposite hR) u.reverse v.reverse (by
    rw [sat_mulOpposite_iff]; simpa using huv)
  rw [sat_mulOpposite_iff] at this
  simpa using this

end MathlibExt.Algebra.SemigroupIdentities.Internal
