/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import MathlibExt.AlgebraicGeometry.BrillNoetherLower
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters

@[expose] public noncomputable section

/-!
# Alternating Čech complexes on principal opens

Alternating cochains whose values are functions regular on the intersections of finitely many
principal opens. For a finite-type algebra of functions over an algebraically closed field,
exactness in positive degree passes between two nonempty finite families of principal opens with the
same nonvanishing locus on characters.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u
variable {k X : Type u} [Field k]

-- Function algebra with a power of `d` as common denominator on `D(d)` and arbitrary values off
-- that open.
def fraction (A : Subalgebra k (X → k)) (d : A) : Subalgebra k (X → k) where
  carrier := {z | ∃ n : ℕ, ∃ t ∈ A, ∀ x, d.val x ≠ 0 → (d.val x) ^ n * z x = t x}
  algebraMap_mem' c := ⟨0, _, A.algebraMap_mem c, fun _ _ ↦ by rw [pow_zero, one_mul]⟩
  add_mem' := by
    rintro a b ⟨n, t, ht, h⟩ ⟨m, u, hu, g⟩
    refine ⟨n + m, _, A.add_mem (A.mul_mem (A.pow_mem d.property m) ht)
      (A.mul_mem (A.pow_mem d.property n) hu), fun x hx ↦ ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, pow_add, ← h x hx, ← g x hx]; ring
  mul_mem' := by
    rintro a b ⟨n, t, ht, h⟩ ⟨m, u, hu, g⟩
    refine ⟨n + m, _, A.mul_mem ht hu, fun x hx ↦ ?_⟩
    simp only [Pi.mul_apply, pow_add, ← h x hx, ← g x hx]; ring

variable {A : Subalgebra k (X → k)}

-- Extension by a sufficiently high power of the second denominator.
theorem extend_fraction (d b : A) (z : X → k) (hz : z ∈ fraction A (d * b)) :
    ∃ n : ℕ, ∀ m ≥ n, b.val ^ m * z ∈ fraction A d := by
  obtain ⟨r, t, ht, h⟩ := hz
  refine ⟨r + 1, fun m hm ↦ ?_⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hm
  rw [hs]
  refine ⟨r, _, mul_mem (A.pow_mem b.property (1 + s)) ht, fun x hx ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.pow_apply]
  by_cases hb : b.val x = 0
  · simp [hb, pow_add]
  · have h' := h x (mul_ne_zero hx hb)
    change (d.val x * b.val x) ^ r * z x = t x at h'
    rw [← h', mul_pow, pow_add, pow_add, pow_add]; ring

-- Regular functions restrict along a principal open refinement.
theorem refine_fraction (d b : A) : fraction A d ≤ fraction A (d * b) := by
  rintro z ⟨n, t, ht, h⟩
  refine ⟨n, _, mul_mem (A.pow_mem b.property n) ht, fun x hx ↦ ?_⟩
  change (d.val x * b.val x) ^ n * z x = (b.val x) ^ n * t x
  rw [mul_pow, ← h x (left_ne_zero_of_mul hx)]; ring

-- Change of a representative away from the principal open.
theorem restrict_eq (d : A) {z t : X → k} (h : ∀ x, d.val x ≠ 0 → z x = t x)
    (hz : z ∈ fraction A d) : t ∈ fraction A d := by
  obtain ⟨n, u, hu, he⟩ := hz
  exact ⟨n, u, hu, fun x hx ↦ by rw [← h x hx, he x hx]⟩

-- Vanishing-denominator extension with one uniform exponent for any finite list.
private theorem extend_many {ι : Type*} [Finite ι] (b : A) (d : ι → A) (z : ι → X → k)
    (hz : ∀ i, z i ∈ fraction A (d i * b)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∀ i, b.val ^ m * z i ∈ fraction A (d i) := by
  classical
  let := Fintype.ofFinite ι
  choose N hN using fun i ↦ extend_fraction (d i) b (z i) (hz i)
  refine ⟨Finset.univ.sup N + 1, Nat.succ_pos _, fun m hm i ↦ hN i m ?_⟩
  exact le_trans (Finset.le_sup (f := N) (Finset.mem_univ i)) (by omega)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u v w
variable {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E] {ι : Type w}

-- Cochains indexed by tuples of length `n`.
abbrev Tuple (ι : Type w) (E : Type v) (n : ℕ) := (Fin n → ι) → E

-- Evaluation after prepending an index.
def insert {n : ℕ} (x : ι) (f : Tuple ι E (n + 1)) : Tuple ι E n := fun a ↦ f (Fin.cons x a)

-- The alternating deletion operator, indexed by length rather than degree.
def del : (n : ℕ) → Tuple ι E n → Tuple ι E (n + 1)
  | 0 => fun f _ ↦ f Fin.elim0
  | n + 1 => fun f a ↦ f (Fin.tail a) - del n (insert (a 0) f) (Fin.tail a)

-- Contraction identity for the alternating deletion operator.
private theorem contraction {n : ℕ} (x : ι) (f : Tuple ι E (n + 1)) :
    insert x (del (n + 1) f) = f - del n (insert x f) := by
  ext a
  simp only [insert, del, Fin.tail_cons, Fin.cons_zero, Pi.sub_apply]

-- Deletion respects addition.
theorem del_add (n : ℕ) (f g : Tuple ι E n) : del n (f + g) = del n f + del n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext a
    change f (Fin.tail a) + g (Fin.tail a) - del n (insert (a 0) f + insert (a 0) g)
      (Fin.tail a) = _
    rw [ih]; simp only [Pi.add_apply, del]; abel

-- Deletion respects scalar multiplication.
theorem del_smul (n : ℕ) (c : k) (f : Tuple ι E n) : del n (c • f) = c • del n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext a
    change c • f (Fin.tail a) - del n (c • insert (a 0) f) (Fin.tail a) = _
    rw [ih]; simp only [Pi.smul_apply, del, smul_sub]

-- The coboundary as a linear map.
def delta (k : Type u) [Field k] [Module k E] (n : ℕ) : Tuple ι E n →ₗ[k] Tuple ι E (n + 1) :=
  { toFun := del n
    map_add' := del_add n
    map_smul' := del_smul n }

private theorem del_zero (n : ℕ) : del n (0 : Tuple ι E n) = 0 := by
  have e := del_add n (0 : Tuple ι E n) 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private theorem del_sub (n : ℕ) (f g : Tuple ι E n) : del n (f - g) = del n f - del n g := by
  rw [eq_sub_iff_add_eq, ← del_add, sub_add_cancel]

-- Alternating deletion squares to zero.
theorem square (n : ℕ) (f : Tuple ι E n) : del (n + 1) (del n f) = 0 := by
  induction n with
  | zero => ext a; simp [del, insert]
  | succ n ih =>
    ext a
    change del (n + 1) f (Fin.tail a) - del (n + 1) (insert (a 0) (del (n + 1) f)) (Fin.tail a) = 0
    rw [contraction, del_sub, ih, sub_zero, sub_self]

-- Any additive map on coefficients commutes with the differential.
theorem natural {F : Type*} [AddCommGroup F] (L : E →+ F) (n : ℕ) (f : Tuple ι E n) :
    del n (L ∘ f) = L ∘ del n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext a
    change L (f (Fin.tail a)) - del n (L ∘ insert (a 0) f) (Fin.tail a) = _
    rw [ih]; simp only [Function.comp_apply, del, map_sub]

-- Alternating cochains, expressed by consecutive insertions.
def Alt : (n : ℕ) → Tuple ι E n → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, f => (∀ x, Alt (n + 1) (insert x f)) ∧
      (∀ x, insert x (insert x f) = 0) ∧
      ∀ x y, insert x (insert y f) = -insert y (insert x f)

variable {n : ℕ} {f g : Tuple ι E n}

private theorem ins_sub (x : ι) (a b : Tuple ι E (n + 1)) :
    insert x (a - b) = insert x a - insert x b := rfl

private theorem del_neg (n : ℕ) (a : Tuple ι E n) : del n (-a) = -del n a := by
  simpa only [del_zero, zero_sub] using del_sub n 0 a

-- Restricting an alternating cochain in one variable.
theorem Alt.ins {f : Tuple ι E (n + 1)} (h : Alt (n + 1) f) (x : ι) : Alt n (insert x f) := by
  cases n with
  | zero => trivial
  | succ n => exact h.1 x

-- The difference of two alternating cochains is alternating.
theorem Alt.sub (hf : Alt n f) (hg : Alt n g) : Alt n (f - g) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun x ↦ ih _ (by omega) (hf.ins x) (hg.ins x), ?_, ?_⟩
      · intro x; rw [ins_sub, ins_sub, hf.2.1, hg.2.1, sub_self]
      · intro x y; rw [ins_sub, ins_sub, ins_sub, ins_sub, hf.2.2 x y, hg.2.2 x y]; abel

-- The differential preserves alternation.
theorem Alt.d (hf : Alt n f) : Alt (n + 1) (del n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x ↦ ?_, ?_, ?_⟩
    · rw [contraction]; exact hf.sub (ih (hf.ins x))
    · intro x
      rw [contraction, ins_sub]
      cases n with
      | zero =>
        ext a
        have ha : a = Fin.elim0 := Subsingleton.elim _ _
        simp only [insert, Pi.sub_apply, Pi.zero_apply, del, ha, sub_self]
      | succ n => rw [contraction, hf.2.1, del_zero, sub_zero, sub_self]
    · intro x y
      rw [contraction, contraction, ins_sub, ins_sub]
      cases n with
      | zero =>
        ext a
        have ha : a = Fin.elim0 := Subsingleton.elim _ _
        simp only [insert, Pi.sub_apply, Pi.neg_apply, del, ha]; abel
      | succ n => rw [contraction, contraction, hf.2.2 x y, del_neg]; abel

private theorem repeat_head {f : Tuple ι E (n + 1)} (h : Alt (n + 1) f) (x : ι)
    (a : Fin n → ι) (i : Fin n) (hi : a i = x) : insert x f a = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨y, b, rfl⟩ := Fin.consCases (motive := fun a : Fin (n + 1) → ι ↦
      ∃ (y : ι) (b : Fin n → ι), a = Fin.cons y b) (fun y b ↦ ⟨y, b, rfl⟩) a
    refine Fin.cases ?_ (fun j ↦ ?_) i hi
    · intro he
      rw [Fin.cons_zero] at he; subst y
      exact congrFun (h.2.1 x) b
    · intro he
      rw [Fin.cons_succ] at he
      change insert y (insert x f) b = 0
      rw [h.2.2, Pi.neg_apply, ih (h.ins y) b j he, neg_zero]

-- A nonzero alternating cochain can only be supported on an injective tuple.
private theorem Alt.injective (hf : Alt n f) (a : Fin n → ι) (h : f a ≠ 0) :
    Function.Injective a := by
  induction n with
  | zero => exact Function.injective_of_subsingleton _
  | succ n ih =>
    obtain ⟨x, b, rfl⟩ := Fin.consCases (motive := fun a : Fin (n + 1) → ι ↦
      ∃ (x : ι) (b : Fin n → ι), a = Fin.cons x b) (fun x b ↦ ⟨x, b, rfl⟩) a
    have hi := ih (hf.ins x) b h
    have hn (i : Fin n) : b i ≠ x := fun e ↦ h (repeat_head hf x b i e)
    intro i j
    refine Fin.cases ?_ (fun s ↦ ?_) i <;> refine Fin.cases ?_ (fun t ↦ ?_) j
    · exact fun _ ↦ rfl
    · simp [Ne.symm (hn t)]
    · simp [hn s]
    · simp [hi.eq_iff]

-- Vanishing of an alternating cochain when tuple length exceeds the cardinality of the finite
-- index set.
theorem Alt.too_long [Fintype ι] (hf : Alt n f) (hn : Fintype.card ι < n) : f = 0 := by
  funext a
  by_contra h
  have he := Fintype.card_le_of_injective _ (hf.injective a h)
  rw [Fintype.card_fin] at he
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u v w
variable {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E]
  {ι : Type w} {n : ℕ}

-- The zero cochain is alternating in every degree.
theorem alt_zero (n : ℕ) : Alt n (0 : Tuple ι E n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      exact ⟨fun _ ↦ ih (n + 1) (by omega), fun _ ↦ rfl, fun _ _ ↦ (neg_zero).symm⟩

private theorem alt_smul {f : Tuple ι E n} (h : Alt n f) (c : k) : Alt n (c • f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun x ↦ ih (n + 1) (by omega) (h.ins x), fun x ↦ ?_, fun x y ↦ ?_⟩
      · change c • insert x (insert x f) = 0
        rw [h.2.1, smul_zero]
      · change c • insert x (insert y f) = -(c • insert y (insert x f))
        rw [h.2.2 x y, smul_neg]

-- The sum of two alternating cochains is alternating.
theorem alt_add {f g : Tuple ι E n} (hf : Alt n f) (hg : Alt n g) : Alt n (f + g) := by
  have h := hf.sub ((alt_zero n).sub hg)
  rwa [zero_sub, sub_neg_eq_add] at h

-- Alternating, regular tuple-cochains. Only the restrictions to the indicated intersections must
-- be regular.
def sections (ι : Type w) {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E]
    (A : Set ι → Submodule k E) (n : ℕ) : Submodule k (Tuple ι E n) where
  carrier := {f | Alt n f ∧ ∀ t, f t ∈ A (Set.range t)}
  zero_mem' := ⟨alt_zero _, fun _ ↦ zero_mem _⟩
  add_mem' := fun hf hg ↦ ⟨alt_add hf.1 hg.1, fun t ↦ add_mem (hf.2 t) (hg.2 t)⟩
  smul_mem' := fun c _ hf ↦ ⟨private_decl% (alt_smul hf.1 c),
    fun t ↦ (A _).smul_mem c (hf.2 t)⟩

private theorem del_regular (A : Set ι → Submodule k E) (h : Monotone A)
    (s : Set ι) (f : Tuple ι E n) (hf : ∀ t, f t ∈ A (s ∪ Set.range t)) :
    ∀ t, del n f t ∈ A (s ∪ Set.range t) := by
  induction n generalizing s with
  | zero =>
    intro t
    exact h (Set.union_subset_union_right _ (by simp)) (hf Fin.elim0)
  | succ n ih =>
    intro t
    have htail : Set.range (Fin.tail t) ⊆ Set.range t := by
      rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
    apply Submodule.sub_mem
    · exact h (Set.union_subset_union_right _ htail) (hf _)
    · let s' : Set ι := {y | y = t 0 ∨ y ∈ s}
      have h1 : s' ∪ Set.range (Fin.tail t) ⊆ s ∪ Set.range t := by
        intro y hy
        rcases hy with (rfl|hy)|hy
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl hy
        · exact Or.inr (htail hy)
      apply h h1
      refine ih s' (insert (t 0) f) ?_ (Fin.tail t)
      intro a
      refine h ?_ (hf (Fin.cons (t 0) a))
      rintro y (hy|⟨i, rfl⟩)
      · exact Or.inl (Or.inr hy)
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact Or.inl (Or.inl (Fin.cons_zero ..))
        · exact Or.inr ⟨j, by simp⟩

-- Coboundary of regular alternating cochains.
def differential (A : Set ι → Submodule k E) (h : Monotone A) (n : ℕ) :
    sections ι A n →ₗ[k] sections ι A (n + 1) :=
  ((delta k n) ∘ₗ (sections ι A n).subtype).codRestrict (sections ι A (n + 1))
    (fun z ↦ ⟨z.property.1.d, by
      have ht := del_regular A h ∅ z.val (by simpa using z.property.2)
      change ∀ t, del n z.val t ∈ A (Set.range t)
      simpa using ht⟩)

-- An algebraic partition that extends all the entries needed to contract a cochain.
def Contracts [Fintype ι] (A : Set ι → Submodule k E) (n : ℕ) : Prop :=
  ∀ z : sections ι A (n + 1), ∃ T : ι → E →ₗ[k] E,
    (∀ x, (∑ i, T i x) = x) ∧
      ∀ i (t : Fin n → ι), T i (insert i z.val t) ∈ A (Set.range t)

private theorem post_alt (T : E →ₗ[k] E) {f : Tuple ι E n} (h : Alt n f) : Alt n (T ∘ f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun x ↦ ih (n + 1) (by omega) (h.ins x), fun x ↦ ?_, fun x y ↦ ?_⟩
      · change T ∘ insert x (insert x f) = _
        rw [h.2.1]; exact funext fun _ ↦ T.map_zero
      · change T ∘ insert x (insert y f) = -(T ∘ insert y (insert x f))
        rw [h.2.2 x y]; exact funext fun _ ↦ T.map_neg _

-- Exactness from the extension and summation identities in `Contracts`.
private theorem exact_of_contracts [Fintype ι] (A : Set ι → Submodule k E) (h : Monotone A)
    (hc : Contracts A n) (z : sections ι A (n + 1)) (hz : differential A h (n + 1) z = 0) :
    ∃ y, differential A h n y = z := by
  obtain ⟨T, ht, ht'⟩ := hc z
  let w (i : ι) : Tuple ι E n := T i ∘ insert i z.val
  have hw (i : ι) : w i ∈ sections ι A n := ⟨post_alt _ (z.property.1.ins i), ht' i⟩
  refine ⟨⟨∑ i, w i, (sections ι A n).sum_mem (fun i _ ↦ hw i)⟩, Subtype.ext ?_⟩
  change delta k n (∑ i, w i) = z.val
  have hz' : del (n + 1) z.val = 0 := congrArg Subtype.val hz
  have he (i : ι) : delta k n (w i) = T i ∘ z.val := by
    have hi := contraction i z.val
    rw [hz'] at hi
    have hd : del n (insert i z.val) = z.val := (sub_eq_zero.mp hi.symm).symm
    change del n ((T i).toAddMonoidHom ∘ insert i z.val) = _
    rw [natural, hd]; rfl
  rw [map_sum]
  simp_rw [he]
  exact funext fun t ↦ (Finset.sum_apply ..).trans (ht (z.val t))

section Principal

variable {X : Type u} {A : Subalgebra k (X → k)} [Fintype ι]

-- Product of the principal denominators indexed by a subset of the finite index set.
def denominator (b : ι → A) (s : Set ι) : A := by
  classical
  exact ∏ i ∈ s.toFinset, b i

-- Scalar functions regular on the intersection, indexed by `s`, of the prescribed principal opens.
def principals (b : ι → A) (s : Set ι) : Submodule k (X → k) :=
  (fraction A (denominator b s)).toSubmodule

-- Adding indices weakens the regularity requirement on an intersection.
theorem principals_mono (b : ι → A) : Monotone (principals b) := by
  classical
  intro s t h
  have hd : denominator b s ∣ denominator b t := by
    unfold denominator
    exact Finset.prod_dvd_prod_of_subset _ _ b (by simpa using h)
  obtain ⟨u, hu⟩ := hd
  unfold principals
  rw [hu]; exact refine_fraction _ u

end Principal
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {ι κ : Type} {k E F : Type u} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup F] [Module k F] {n : ℕ}

-- Applying a different coefficient homomorphism on each intersection preserves alternation.
theorem alt_map {f : Tuple ι E n} (h : Alt n f) (T : Set ι → E →ₗ[k] F) :
    Alt n (fun t ↦ T (Set.range t) (f t)) := by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hi := ih (n + 1) (by omega) (h.ins x) (fun S ↦ T (Insert.insert x S))
        convert hi using 1
        funext t
        change T (Set.range (Fin.cons x t : Fin (n + 2) → ι)) (insert x f t) = _
        rw [Fin.range_cons]
      · funext a
        change T _ (insert x (insert x f) a) = 0
        rw [h.2.1, Pi.zero_apply, map_zero]
      · funext a
        simp only [insert, Pi.neg_apply, Fin.range_cons]
        have hxy := congrFun (h.2.2 x y) a
        simp only [insert, Pi.neg_apply] at hxy
        rw [hxy, map_neg, Set.insert_comm x y]

-- Lifting alternating cochains using the specified pointwise lifting hypothesis.
theorem lift_sections (A : Set ι → Submodule k E) (L : E →ₗ[k] F)
    (z : Tuple ι F n) (hz : Alt n z)
    (h : ∀ t, ∃ x ∈ A (Set.range t), L x = z t) :
    ∃ x ∈ sections ι A n, ∀ t, L (x t) = z t := by
  have ex (S : Set ι) : ∃ s : F →ₗ[k] E, (∀ v, s v ∈ A S) ∧
      ∀ v ∈ A S, L (s (L v)) = L v := by
    let f := L ∘ₗ (A S).subtype
    obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
    obtain ⟨j, hj⟩ := r.exists_extend
    refine ⟨(A S).subtype ∘ₗ j, fun v ↦ (j v).property, fun v hv ↦ ?_⟩
    let x : A S := ⟨v, hv⟩
    have he : j (f x) = r (f.rangeRestrict x) := LinearMap.congr_fun hj (f.rangeRestrict x)
    change f (j (f x)) = f x
    rw [he]; exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict x))
  choose s hs hL using ex
  refine ⟨_, ⟨alt_map hz s, fun t ↦ hs _ _⟩, fun t ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := h t
  rw [← hx']; exact hL _ _ hx

-- The linear map evaluating a cochain at one tuple of indices.
private def project (k : Type u) [Field k] {E : Type u} [AddCommGroup E] [Module k E]
    (t : Fin n → ι) : Tuple ι E n →ₗ[k] E := LinearMap.proj t

-- Alternation in a function space can be tested pointwise.
private theorem pointwise_alt {m : ℕ} (f : Tuple ι (Tuple κ E m) n) :
    Alt n f ↔ ∀ t, Alt n (fun s ↦ f s t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Alt]
    | 1 => simp [Alt]
    | n + 2 =>
      constructor
      · intro h t
        refine ⟨fun x ↦ (ih _ (by omega) (insert x f)).mp (h.ins x) t, fun x ↦ ?_, fun x y ↦ ?_⟩
        · exact funext fun a ↦ congrFun (congrFun (h.2.1 x) a) t
        · exact funext fun a ↦ congrFun (congrFun (h.2.2 x y) a) t
      · intro h
        refine ⟨fun x ↦ (ih _ (by omega) _).mpr fun t ↦ (h t).ins x, fun x ↦ ?_, fun x y ↦ ?_⟩
        · exact funext fun a ↦ funext fun t ↦ congrFun ((h t).2.1 x) a
        · exact funext fun a ↦ funext fun t ↦ congrFun ((h t).2.2 x y) a

-- Exactness of the augmented tuple complex in length `n+1`.
def ExactAt (A : Set ι → Submodule k E) (n : ℕ) : Prop :=
  ∀ z ∈ sections ι A (n + 1), del (n + 1) z = 0 → ∃ x ∈ sections ι A n, del n x = z

-- Extension by a partition of unity suffices for exactness.
theorem exactAt_of_contracts [Fintype ι] (A : Set ι → Submodule k E) (ha : Monotone A)
    (h : Contracts A n) : ExactAt A n := by
  intro z hz hd
  obtain ⟨x, hx⟩ := exact_of_contracts A ha h (⟨z, hz⟩) (Subtype.ext hd)
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

-- The rows of a cover by the `κ`-sets inside each `ι` intersection.
private def two (A : Set ι → Set κ → Submodule k E) (i j : ℕ) :=
  sections ι (fun S ↦ sections κ (A S) j) i

-- The order of taking the two intersections does not affect the space of cochains.
private theorem transpose_mem (A : Set ι → Set κ → Submodule k E) {i j : ℕ}
    {f : Tuple ι (Tuple κ E j) i} (h : f ∈ two A i j) :
    Function.swap f ∈ two (Function.swap A) j i := by
  refine ⟨(pointwise_alt _).mpr fun t ↦ (h.2 t).1, fun t ↦ ⟨(pointwise_alt f).mp h.1 t, ?_⟩⟩
  exact fun s ↦ (h.2 s).2 t

-- The componentwise differential respects the other alternation and restriction.
private theorem inner_mem (A : Set ι → Set κ → Submodule k E) (ha : ∀ S, Monotone (A S))
    {i j : ℕ} {f : Tuple ι (Tuple κ E j) i} (h : f ∈ two A i j) :
    (fun t ↦ del j (f t)) ∈ two A i (j + 1) := by
  exact ⟨alt_map h.1 (fun _ ↦ delta k j), fun t ↦
    (differential (A _) (ha _) j ⟨f t, h.2 t⟩).property⟩

-- The two differentials commute with transposition.
private theorem swap_del (k : Type u) [Field k] {G : Type u} [AddCommGroup G] [Module k G]
    {i j : ℕ} (f : Tuple ι (Tuple κ G j) i) :
    Function.swap (del i f) = fun t ↦ del i (Function.swap f t) := by
  funext t
  exact (natural (project k t : Tuple κ G j →ₗ[k] G).toAddMonoidHom i f).symm

-- Exactness on the intersection given by every `i`-tuple yields exactness of the `i`-th row of the
-- double complex.
private theorem inner_exact (A : Set ι → Set κ → Submodule k E) {i j : ℕ}
    (hex : ∀ t : Fin i → ι, ExactAt (A (Set.range t)) j)
    {z : Tuple ι (Tuple κ E (j + 1)) i} (hz : z ∈ two A i (j + 1))
      (h : ∀ t, del (j + 1) (z t) = 0) :
    ∃ w ∈ two A i j, ∀ t, del j (w t) = z t := by
  exact lift_sections (fun S ↦ sections κ (A S) j) (delta k j) z hz.1
    (fun t ↦ hex t (z t) (hz.2 t) (h t))

section Comparison

variable (A : Set ι → Set κ → Submodule k E)
    (hv : ∀ t, Monotone (fun s ↦ A s t)) (hh : ∀ s, Monotone (A s))

include hv in
private theorem outer_mono (j : ℕ) : Monotone (fun s ↦ sections κ (A s) j) := by
  intro s t h f hf
  exact ⟨hf.1, fun u ↦ hv _ h (hf.2 u)⟩

private theorem outer_exact {i j : ℕ}
    (hex : ∀ t : Fin j → κ, ExactAt (fun s ↦ A s (Set.range t)) i)
    {z : Tuple ι (Tuple κ E j) (i + 1)} (hz : z ∈ two A (i + 1) j) (h : del (i + 1) z = 0) :
    ∃ w ∈ two A i j, del i w = z := by
  have he : ∀ t, del (i + 1) (Function.swap z t) = 0 := by
    intro t
    rw [← show Function.swap (del (i + 1) z) t = _ from congrFun (swap_del k z) t, h]; rfl
  obtain ⟨x, hx, hx'⟩ := inner_exact (Function.swap A) hex (transpose_mem A hz) he
  refine ⟨Function.swap x, transpose_mem _ hx, ?_⟩
  have ht := (swap_del k (Function.swap x)).trans (funext hx')
  exact funext fun s ↦ funext fun t ↦ congrFun (congrFun ht t) s

include hv hh in
-- Comparison in positive degree under the two families of exactness hypotheses on nonempty
-- intersections.
theorem compare [Nonempty ι] [Nonempty κ] (n : ℕ)
    (ha : ∀ i j, ∀ t : Fin (i + 1) → ι, ExactAt (A (Set.range t)) j)
    (hb : ∀ j i, ∀ t : Fin (j + 1) → κ, ExactAt (fun s ↦ A s (Set.range t)) i)
    (he : ExactAt (fun s ↦ A s ∅) (n + 1)) : ExactAt (A ∅) (n + 1) := by
  intro z hz h0
  have lift {i j : ℕ} (f : Tuple ι (Tuple κ E j) i) (hf : f ∈ two A i j) :
      del i f ∈ two A (i + 1) j :=
    (differential _ (outer_mono A hv j) i ⟨f, hf⟩).property
  have key (i j : ℕ) (hij : i + j = n) (x : Tuple ι (Tuple κ E (j + 2)) (i + 1))
      (hx : x ∈ two A (i + 1) (j + 2)) (hd : del (i + 1) x = 0)
      (hc : ∀ t, del (j + 2) (x t) = 0) :
      ∃ y ∈ two A (i + 1) (j + 1), del (i + 1) y = 0 ∧ ∀ t, del (j + 1) (y t) = x t := by
    induction j generalizing i with
    | zero =>
      obtain ⟨y, hy, hy'⟩ := inner_exact A (ha i 1) hx hc
      let w := del (i + 1) y
      have hw : w ∈ two A (i + 2) 1 := lift _ hy
      have hw' : ∀ t, del 1 (w t) = 0 := by
        have h₁ := natural (delta k 1).toAddMonoidHom (i + 1) y
        have h₂ : (delta k 1).toAddMonoidHom ∘ y = x := funext hy'
        rw [h₂, hd] at h₁
        exact fun t ↦ congrFun h₁.symm t
      obtain ⟨a, ha₁, ha₂⟩ := inner_exact A (ha (i + 1) 0) hw hw'
      let g := fun t ↦ a t (Fin.elim0 : Fin 0 → κ)
      have hg : g ∈ sections ι (fun s ↦ A s ∅) (i + 2) := by
        refine ⟨(pointwise_alt a).mp ha₁.1 _, fun t ↦ ?_⟩
        simpa using (ha₁.2 t).2 (Fin.elim0 : Fin 0 → κ)
      have hk : Nonempty κ := inferInstance
      let u : Fin 1 → κ := fun _ ↦ hk.some
      have hu : g = Function.swap w u := funext fun t ↦ congrFun (ha₂ t) u
      have hgd : del (i + 2) g = 0 := by
        rw [hu, ← show Function.swap (del (i + 2) w) u = _ from congrFun (swap_del k w) u]
        unfold w; rw [square]; rfl
      have hi : i = n := by omega
      subst i
      obtain ⟨b, hb₁, hb₂⟩ := he g hg hgd
      let b' : Tuple ι (Tuple κ E 1) (n + 1) := fun t _ ↦ b t
      have hb' : b' ∈ two A (n + 1) 1 :=
        ⟨(pointwise_alt b').mpr fun _ ↦ hb₁.1, fun t ↦ ⟨by trivial, fun _ ↦
          hh _ (Set.empty_subset _) (hb₁.2 t)⟩⟩
      have hw'' : del (n + 1) b' = w := by
        funext t v
        have h₁ := congrFun (congrFun (swap_del k b') v) t
        exact h₁.trans ((congrFun hb₂ t).trans (congrFun (ha₂ t) v))
      refine ⟨y - b', sub_mem hy hb', ?_, fun t ↦ ?_⟩
      · change delta k (n + 1) (y - b') = 0
        rw [map_sub]; exact sub_eq_zero.mpr hw''.symm
      · change delta k 1 (y t - b' t) = _
        rw [map_sub, show delta k 1 (b' t) = 0 from funext fun a ↦ sub_self _,
          sub_zero]; exact hy' t
    | succ j ih =>
      obtain ⟨y, hy, hy'⟩ := inner_exact A (ha i (j + 2)) hx hc
      have h₁ := natural (delta k (j + 2)).toAddMonoidHom (i + 1) y
      rw [show (delta k (j + 2)).toAddMonoidHom ∘ y = x from funext hy', hd] at h₁
      obtain ⟨w, hw, hw₁, hw₂⟩ := ih (i + 1) (by omega) _ (lift _ hy) (square _ _)
        (fun t ↦ congrFun h₁.symm t)
      obtain ⟨b, hb₁, hb₂⟩ := outer_exact A (hb j (i + 1)) hw hw₁
      let b' := fun t ↦ del (j + 1) (b t)
      have hb' : b' ∈ two A (i + 1) (j + 2) := inner_mem A hh hb₁
      have h₂ : del (i + 1) b' = del (i + 1) y := by
        have e := natural (delta k (j + 1)).toAddMonoidHom (i + 1) b
        rw [hb₂] at e; exact e.trans (funext hw₂)
      refine ⟨y - b', sub_mem hy hb', ?_, fun t ↦ ?_⟩
      · change delta k (i + 1) (y - b') = 0
        rw [map_sub]; exact sub_eq_zero.mpr h₂.symm
      · change delta k (j + 2) (y t - b' t) = _
        rw [map_sub, show delta k (j + 2) (b' t) = 0 from square _ _, sub_zero]
        exact hy' t
  let x : Tuple ι (Tuple κ E (n + 2)) 0 := fun _ ↦ z
  have hx : x ∈ two A 0 (n + 2) := ⟨by trivial, fun t ↦ by simpa [x] using hz⟩
  obtain ⟨y, hy, hy₁, hy₂⟩ := key 0 n (zero_add _) (del 0 x) (lift _ hx) (square _ _)
    (fun _ ↦ h0)
  obtain ⟨w, hw, hw'⟩ := outer_exact A (hb n 0) hy hy₁
  let a : Fin 0 → ι := Fin.elim0
  refine ⟨w a, by simpa [a] using hw.2 a, ?_⟩
  have hi : Nonempty ι := by assumption
  have h₁ := hy₂ (fun _ ↦ hi.some)
  rw [← hw'] at h₁; exact h₁

end Comparison
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k X : Type u} [Field k] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : Subalgebra k (X → k)}

-- Sections on intersections with a fixed principal open indexed by `a`.
private def localized (a : A) (b : ι → A) (s : Set ι) : Submodule k (X → k) :=
  (fraction A (a * denominator b s)).toSubmodule

private theorem denom_dvd (b : ι → A) {s t : Set ι} (h : s ⊆ t) :
    denominator b s ∣ denominator b t := by
  classical
  unfold denominator
  exact Finset.prod_dvd_prod_of_subset _ _ b (by simpa using h)

-- The localization spaces increase on smaller opens.
private theorem localized_mono (a : A) (b : ι → A) : Monotone (localized a b) := by
  intro s t h
  obtain ⟨u, hu⟩ := denom_dvd b h
  unfold localized; rw [hu, ←mul_assoc]; exact refine_fraction _ _

-- The denominator after adjoining an index divides the old one times the new factor.
theorem denom_cons {n : ℕ} (b : ι → A) (i : ι) (t : Fin n → ι) :
    denominator b (Set.range (Fin.cons i t : Fin (n + 1) → ι)) ∣
      denominator b (Set.range t) * b i := by
  classical
  let T := Set.range t
  let s := Set.range (Fin.cons i t : Fin (n + 1) → ι)
  have ht (j : ι) (h : j ∈ s) : j = i ∨ j ∈ T := by
    obtain ⟨k, rfl⟩ := h
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · exact Or.inl (by simp)
    · exact Or.inr ⟨l, by simp⟩
  by_cases hi : i ∈ T
  · exact dvd_mul_of_dvd_left (denom_dvd b (fun j hj ↦ (ht j hj).elim (fun e ↦ e.symm ▸ hi) id)) _
  · have he (v : Set ι) (hv : i ∉ v) :
        denominator b v * b i = ∏ j ∈ Insert.insert i v.toFinset, b j := by
      rw [Finset.prod_insert (by simpa using hv), mul_comm]; rfl
    rw [he _ hi]; unfold denominator
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro j hj
    have mem (s : Set ι) : j ∈ s.toFinset ↔ j ∈ s := Set.mem_toFinset
    rw [Finset.mem_insert, mem T]
    exact ht j ((mem s).mp hj)

-- A cover condition tested on all characters, including on any branch not represented in an
-- initial parametrization.
private def Covers (a : A) (b : ι → A) : Prop :=
  ∀ φ : A →ₐ[k] k, φ a ≠ 0 → ∃ i, φ (b i) ≠ 0

variable [IsAlgClosed k] [Algebra.FiniteType k A]

-- A partition subordinate to the indicated powers on a principal open, using the character cover
-- condition for a finite-type algebra over an algebraically closed field.
private theorem localized_partition (a : A) (b : ι → A) (h : Covers a b) (r : ℕ) :
    ∃ (m : ℕ) (c : ι → A), (∑ i, c i * b i ^ r) = a ^ m := by
  have := isJacobsonRing_of_finiteType (A := k) (B := A)
  have ha : a ∈ (Ideal.span (Set.range (fun i ↦ b i ^ r))).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro I ⟨hle, hI⟩
    obtain ⟨φ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) I
    have hφ : RingHom.ker φ = I := heqPoint
    by_contra hn
    rw [← hφ, RingHom.mem_ker] at hn
    obtain ⟨i, hi⟩ := h φ hn
    have he : (b i) ^ r ∈ I := hle (Ideal.subset_span (Set.mem_range_self i))
    rw [← hφ, RingHom.mem_ker, map_pow] at he
    exact (pow_ne_zero r hi) he
  obtain ⟨m, hm⟩ := ha
  exact ⟨m, Ideal.mem_span_range_iff_exists_fun.mp hm⟩

private theorem weights [Nonempty ι] (a : A) (b : ι → A) (h : Covers a b) (r : ℕ) :
    ∃ e : ι → X → k, (∑ i, e i) = 1 ∧ ∀ i, ∃ c ∈ fraction A a,
      ∀ x, a.val x ≠ 0 → e i x = c x * (b i).val x ^ r := by
  classical
  obtain ⟨m, c, hc⟩ := localized_partition a b h r
  let j := Classical.arbitrary ι
  let e (i : ι) (x : X) := if a.val x = 0 then (if i = j then 1 else 0) else
    (a.val x ^ m)⁻¹ * (c i * b i ^ r).val x
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · funext x
    rw [Finset.sum_apply]
    by_cases hx : a.val x = 0
    · simp [e, hx]
    · have he := congrArg A.val hc
      rw [map_sum] at he
      change (∑ i, (c i * b i ^ r).val) = (a ^ m).val at he
      simp only [e, hx, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_apply, he]
      exact inv_mul_cancel₀ (pow_ne_zero m hx)
  · refine ⟨fun x ↦ (a.val x ^ m)⁻¹ * (c i).val x, ⟨m, _, (c i).property, ?_⟩, ?_⟩
    · intro x hx; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hx), one_mul]
    · intro x hx; simp [e, hx, mul_assoc]

-- Exactness on a principal open under the character cover and finite-type hypotheses over an
-- algebraically closed field.
private theorem localized_exact [Nonempty ι] (a : A) (b : ι → A) (h : Covers a b) (n : ℕ) :
    ExactAt (localized a b) n := by
  classical
  apply exactAt_of_contracts _ (localized_mono a b)
  intro z
  let D := fun t : Fin n → ι ↦ a * denominator b (Set.range t)
  have hz (i : ι) (t : Fin n → ι) : insert i z.val t ∈ fraction A (D t * b i) := by
    obtain ⟨u, hu⟩ := denom_cons b i t
    unfold D; rw [mul_assoc, hu, ←mul_assoc]
    exact refine_fraction _ _ (z.property.2 (Fin.cons i t))
  choose N hn hN using fun i ↦ extend_many (b i) D (insert i z.val) (hz i)
  let r := Finset.univ.sup N
  obtain ⟨e, he, he'⟩ := weights a b h r
  refine ⟨fun i ↦ LinearMap.mulLeft k (e i), fun x ↦ ?_, fun i t ↦ ?_⟩
  · change (∑ i, e i * x) = x
    rw [← Finset.sum_mul, he, one_mul]
  · obtain ⟨c, hc, hc'⟩ := he' i
    have ht := hN i r (Finset.le_sup (f := N) (Finset.mem_univ i)) t
    apply restrict_eq (D t) _ (mul_mem (refine_fraction _ _ hc) ht)
    intro x hx
    change c x * ((b i).val x ^ r * insert i z.val t x) = e i x * insert i z.val t x
    rw [hc' x (left_ne_zero_of_mul hx), mul_assoc]

-- Transfer of positive-degree exactness between finite principal covers with the same nonvanishing
-- locus on characters of the finite-type algebra over an algebraically closed field.
theorem compare_principal [Nonempty ι] [Nonempty κ] (b : ι → A) (c : κ → A)
    (h : ∀ φ : A →ₐ[k] k, (∃ i, φ (b i) ≠ 0) ↔ ∃ j, φ (c j) ≠ 0) (n : ℕ)
    (he : ExactAt (principals b) (n + 1)) : ExactAt (principals c) (n + 1) := by
  classical
  let B := fun s ↦ localized (denominator b s) c
  have hb (t : Set κ) : (fun s ↦ B s t) = localized (denominator c t) b := by
    funext s; simp only [B, localized, mul_comm (denominator b s)]
  have h0 {J : Type} [Fintype J] (p : J → A) : denominator p ∅ = 1 := by simp [denominator]
  have hc (s : Set ι) : Monotone (B s) := localized_mono _ _
  have hm (t : Set κ) : Monotone (fun s ↦ B s t) := by rw [hb]; exact localized_mono _ _
  have h₁ : B ∅ = principals c := by funext t; simp [B, localized, h0, principals]
  have h₂ : (fun s ↦ B s ∅) = principals b := by rw [hb]; funext s; simp [localized, h0, principals]
  have pick {J : Type} [Fintype J] (p : J → A) (φ : A →ₐ[k] k) (l : ℕ)
      (t : Fin (l + 1) → J) (ht : φ (denominator p (Set.range t)) ≠ 0) : ∃ i, φ (p i) ≠ 0 := by
    unfold denominator at ht
    rw [map_prod] at ht
    have mem (s : Set J) (i : J) : i ∈ s.toFinset ↔ i ∈ s := Set.mem_toFinset
    exact ⟨t 0, (Finset.prod_ne_zero_iff.mp ht) _
      ((mem (Set.range t) _).mpr (Set.mem_range_self 0))⟩
  rw [← h₁]
  apply compare B hm hc n _ _ (h₂.symm ▸ he)
  · exact fun i j t ↦ localized_exact _ _ (fun φ hφ ↦ (h φ).mp (pick b φ i t hφ)) j
  · intro j i t
    rw [hb]; exact localized_exact _ _ (fun φ hφ ↦ (h φ).mpr (pick c φ j t hφ)) i

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover
