/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Reduction

/-!
# Bi-invariant functions on the special linear group

Over a finite field, upper unitriangular double cosets of the special linear group have monomial
representatives (`monomial`). For field size `p ^ k` with `p` prime, it therefore suffices to test
bi-invariant functions with the translated sum identities of `Detects` on these representatives
(`norm_of_monomial`). For a field of size `p ^ k` with `k > 0`, `rule_exists` turns a nonzero
solution into one satisfying a rule that transports nonzero monomial values to the reversing
permutation (`descend_rule`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

namespace Flags

variable {n p : ℕ} {F : Type} [Field F]

/-- Upper unitriangularity expressed entry by entry. -/
def Upper (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, j ≤ i → A i j = if i = j then 1 else 0

/-- The identity is upper unitriangular. -/
lemma upper_one : Upper (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j _
  rw [Matrix.one_apply]

/-- Upper unitriangularity is stable under multiplication. -/
lemma upper_mul {A B : Matrix (Fin n) (Fin n) F} (ha : Upper A) (hb : Upper B) : Upper (A * B) := by
  intro i j h
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ha i i le_rfl, hb i j h, ite_eq_left rfl, one_mul]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rw [ha i k hlt.le, ite_eq_right hk.symm, zero_mul]
  · rw [hb k j (h.trans hgt.le), ite_eq_right (ne_of_gt (h.trans_lt hgt)), mul_zero]

private lemma upper_det {A : Matrix (Fin n) (Fin n) F} (ha : Upper A) : A.det = 1 := by
  have hu : A.IsUpperTriangular := by
    intro i j hij
    exact (ha i j (le_of_lt hij)).trans (ite_eq_right (ne_of_gt hij))
  rw [Matrix.det_of_isUpperTriangular hu]
  exact Finset.prod_eq_one (fun i _ => (ha i i le_rfl).trans (ite_eq_left rfl))

variable [Finite F]

/-- The upper unitriangular subgroup of the special linear group over a finite field. -/
def U (n : ℕ) (F : Type) [Field F] [Finite F] : Subgroup (SL(n, F)) where
  carrier := {g | Upper g.val}
  one_mem' := upper_one
  mul_mem' {a b} ha hb := upper_mul ha hb
  inv_mem' {a} ha := by
    have hp (i : ℕ) : Upper (a ^ i).val := by
      induction i with
      | zero => rw [pow_zero]; exact upper_one
      | succ i ih => rw [pow_succ]; exact upper_mul ih ha
    have heq : a⁻¹ = a ^ (orderOf a - 1) := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    rw [heq]; exact hp _

/-- Over a field of p-power size this subgroup is a p-group. -/
theorem U_pgroup [Fact p.Prime] {k : ℕ} (hF : Nat.card F = p ^ k) : IsPGroup p (U n F) := by
  classical
  let I := {x : Fin n × Fin n // x.1 < x.2}
  let eval : U n F → (I → F) := fun a x => a.val.val x.val.1 x.val.2
  have hi : Function.Injective eval := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rcases lt_or_ge i j with hlt | hge
    · exact congrFun h (⟨(i,j), hlt⟩ : I)
    · exact (a.2 i j hge).trans (b.2 i j hge).symm
  have hs : Function.Surjective eval := by
    intro f
    let A := Matrix.of fun i j : Fin n => if h : i < j then f ⟨(i,j), h⟩ else if i = j then 1 else 0
    have ha : Upper A := fun i j h => dite_eq_right (not_lt.mpr h)
    refine ⟨⟨⟨A, upper_det ha⟩, ha⟩, ?_⟩
    funext x
    exact dite_eq_left x.2
  apply IsPGroup.iff_card.mpr
  exact ⟨k * Nat.card I, by rw [Nat.card_congr (Equiv.ofBijective eval ⟨hi,hs⟩),
    Nat.card_fun, hF, pow_mul]⟩

private lemma clear_left (g : SL(n, F)) (i j : Fin n) :
    ∃ u : U n F, ∀ a b, (u.val * g).val a b = g.val a b -
      (if a < i then g.val a j / g.val i j else 0) * g.val i b := by
  let c (a : Fin n) : F := if a < i then g.val a j / g.val i j else 0
  let M := Matrix.of fun a b : Fin n => if b = i then c a else 0
  have hm : Upper (1 - M) := by
    intro a b h
    rw [Matrix.sub_apply, Matrix.one_apply, show M a b = 0 from ?_, sub_zero]
    by_cases hb : b = i
    · subst b; simp [M, c, not_lt.mpr h]
    · simp [M, hb]
  refine ⟨⟨⟨1 - M, upper_det hm⟩, hm⟩, ?_⟩
  intro a b
  change ((1 - M) * g.val) a b = _
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp [M, c]

private lemma clear_right (g : SL(n, F)) (i j : Fin n) :
    ∃ u : U n F, ∀ a b, (g * u.val).val a b = g.val a b -
      g.val a j * (if j < b then g.val i b / g.val i j else 0) := by
  let c (b : Fin n) : F := if j < b then g.val i b / g.val i j else 0
  let M := Matrix.of fun a b : Fin n => if a = j then c b else 0
  have hm : Upper (1 - M) := by
    intro a b h
    rw [Matrix.sub_apply, Matrix.one_apply, show M a b = 0 from ?_, sub_zero]
    by_cases ha : a = j
    · subst a; simp [M, c, not_lt.mpr h]
    · simp [M, ha]
  refine ⟨⟨⟨1 - M, upper_det hm⟩, hm⟩, ?_⟩
  intro a b
  change (g.val * (1 - M)) a b = _
  rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
  simp [M, c]

/-- A nonzero entry alone in both its row and its column. -/
def Pivot (g : SL(n, F)) (i j : Fin n) : Prop :=
  g.val i j ≠ 0 ∧ (∀ a, a ≠ i → g.val a j = 0) ∧ (∀ b, b ≠ j → g.val i b = 0)

omit [Finite F] in
private lemma col_nonzero (g : SL(n, F)) (j : Fin n) : ∃ i, g.val i j ≠ 0 := by
  by_contra! hz
  have h : g⁻¹.val * g.val = (1 : Matrix (Fin n) (Fin n) F) :=
    congrArg Subtype.val (inv_mul_cancel g)
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) F => M j j) h
  simp [Matrix.mul_apply, hz] at he

private lemma step (g : SL(n, F)) (j : Fin n) (hprev : ∀ b < j, ∃ a, Pivot g a b) :
    ∃ l r : U n F, ∀ b ≤ j, ∃ a, Pivot (l.val * g * r.val) a b := by
  classical
  let C := Finset.univ.filter (fun i => g.val i j ≠ 0)
  have hC : C.Nonempty := by
    obtain ⟨i, hi⟩ := col_nonzero g j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := C.max' hC
  have hp := (Finset.mem_filter.mp (C.max'_mem hC)).2
  change g.val i j ≠ 0 at hp
  have hright (b : Fin n) (hb : b < j) : g.val i b = 0 := by
    obtain ⟨a, _, ha, ha'⟩ := hprev b hb
    exact ha _ (fun e => hp (e.symm ▸ ha' j hb.ne'))
  obtain ⟨r, hr⟩ := clear_right g i j
  let B := g * r.val
  have hB (a b : Fin n) (hb : b ≤ j) : B.val a b = g.val a b := by
    unfold B
    rw [hr, ite_eq_right (not_lt.mpr hb), mul_zero, sub_zero]
  have hpi : B.val i j ≠ 0 := by rwa [hB _ j le_rfl]
  have hrow (b : Fin n) (hb : b ≠ j) : B.val i b = 0 := by
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hB i b h.le, hright b h]
    unfold B
    rw [hr, ite_eq_left h, mul_div_cancel₀ _ hp, sub_self]
  obtain ⟨l, hl⟩ := clear_left B i j
  have hrest (a b : Fin n) (hb : b ≠ j) : (l.val * B).val a b = B.val a b := by
    rw [hl, hrow _ hb, mul_zero, sub_zero]
  have hcol (a : Fin n) (ha : a ≠ i) : (l.val * B).val a j = 0 := by
    rw [hl]
    rcases lt_or_gt_of_ne ha with h | h
    · rw [ite_eq_left h, div_mul_cancel₀ _ hpi, sub_self]
    · rw [ite_eq_right h.not_gt, zero_mul, sub_zero, hB _ j le_rfl]
      by_contra ha'
      exact h.not_ge (Finset.le_max' C a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩))
  refine ⟨l, r, ?_⟩
  rw [mul_assoc]
  change ∀ b ≤ j, ∃ a, Pivot (l.val * B) a b
  intro b hb
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨i, by simpa [hl] using hpi, hcol, fun k hk => (hrest i k hk).trans (hrow k hk)⟩
  obtain ⟨a, hab, ha, ha'⟩ := hprev b hb
  have hai : a ≠ i := fun e => hab (e.symm ▸ hright _ hb)
  refine ⟨a, ?_, ?_, ?_⟩
  · rwa [hrest _ _ hb.ne, hB _ _ hb.le]
  · intro z hz
    rw [hrest _ _ hb.ne, hB _ _ hb.le, ha z hz]
  · intro z hz
    by_cases he : z = j
    · exact he.symm ▸ hcol _ hai
    rw [hrest _ _ he]
    unfold B
    rw [hr, ha' z hz, ha' j hb.ne', zero_mul, sub_zero]

/-- Over a finite field, upper unitriangular double cosets have monomial representatives. -/
theorem monomial (g : SL(n, F)) : ∃ (l r : U n F) (σ : Equiv.Perm (Fin n)),
    ∀ j, Pivot (l.val * g * r.val) (σ j) j := by
  have aux (k : ℕ) : ∃ l r : U n F, ∀ b : Fin n, b.val < k → ∃ a,
    Pivot (l.val * g * r.val) a b := by
    induction k with
    | zero => exact ⟨1, 1, fun b h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨l, r, h⟩ := ih
      by_cases hk : k < n
      · let j : Fin n := ⟨k, hk⟩
        obtain ⟨l', r', h'⟩ := step (l.val * g * r.val) j h
        refine ⟨l' * l, r * r', fun b hb => ?_⟩
        simpa only [Subgroup.coe_mul, mul_assoc] using h' b (show b.val ≤ k from
          Nat.le_of_lt_succ hb)
      exact ⟨l, r, fun b _ => h b (by omega)⟩
  obtain ⟨l, r, h⟩ := aux n
  choose σ hσ using (fun j => h j j.isLt)
  have hi : Function.Injective σ := by
    intro j k hjk
    by_contra he
    have h₀ := (hσ j).2.2 k (Ne.symm he)
    rw [hjk] at h₀
    exact (hσ k).1 h₀
  exact ⟨l, r, Equiv.ofBijective σ ⟨hi, Finite.surjective_of_injective hi⟩, hσ⟩

/-- All two-sided translates sum to zero over the indicated projective periods. -/
def Detects (p : ℕ) (f : SL(n, F) → ZMod p) : Prop :=
  ∀ x : SL(n, F), Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) x) → ∀ a b : SL(n, F),
    (∑ i ∈ Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)),
      f (a * x ^ i * b)) = 0

/-- Invariance under the upper unitriangular subgroup on both sides. -/
def Bi (f : SL(n, F) → ZMod p) : Prop :=
  ∀ l r : U n F, ∀ g, f (l.val * g * r.val) = f g

/-- Over a field of size `p ^ k` with `p` prime, testing bi-invariant coefficients satisfying
`Detects p` on monomial matrices suffices for the norm test. -/
theorem norm_of_monomial [Fact p.Prime] {k : ℕ} (hF : Nat.card F = p ^ k)
    (ht : ∀ f : SL(n, F) → ZMod p, Bi f → Detects p f → ∀ (g : SL(n, F)) (σ : Equiv.Perm (Fin n)),
      (∀ j, Pivot g (σ j) j) → f g = 0) : NormTest (PSL(n, F)) p := by
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  let V := (U n F).map π
  apply norm_of_cosets V ((U_pgroup hF).map π)
  intro d h₁ h₂
  let f := d ∘ π
  have hbi : Bi f := by
    intro l r g
    let a : V := ⟨π l.val, ⟨_, l.2, rfl⟩⟩
    let b : V := ⟨π r.val, ⟨_, r.2, rfl⟩⟩
    simpa only [f, Function.comp_apply, map_mul, Subgroup.coe_inv, inv_inv] using! h₁ a⁻¹ b (π g)
  have hdet : Detects p f := by
    intro x hx a b
    simpa only [f, Function.comp_apply, map_mul, map_pow] using! h₂ (π x) hx (π a) (π b)
  funext y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) y
  obtain ⟨l,r,σ,hg⟩ := monomial g
  exact (hbi l r g).symm.trans (ht f hbi hdet _ σ hg)

section Cells
open Matrix.SpecialLinearGroup

/-- Each column has its pivot in the row specified by the permutation. -/
abbrev Mono (g : SL(n, F)) (σ : Equiv.Perm (Fin n)) := ∀ j, Pivot g (σ j) j

variable {g h : SL(n, F)} {σ τ : Equiv.Perm (Fin n)}

omit [Finite F] in
/-- Multiplication on the left by a monomial matrix permutes and scales rows. -/
lemma mono_left (hg : Mono g σ) (a : SL(n, F)) (i j : Fin n) :
    (g * a).val (σ i) j = g.val (σ i) i * a.val i j := by
  change (g.val * a.val) _ _ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro k _ hk
  rw [(hg i).2.2 k hk, zero_mul]

omit [Finite F] in
/-- Multiplication on the right by a monomial matrix permutes and scales columns. -/
lemma mono_right (hg : Mono g σ) (a : SL(n, F)) (i j : Fin n) :
    (a * g).val i j = a.val i (σ j) * g.val (σ j) j := by
  change (a.val * g.val) _ _ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)]
  intro k _ hk
  rw [(hg j).2.1 k hk, mul_zero]

omit [Finite F] in
/-- The permutations of monomial matrices compose under multiplication. -/
lemma mono_mul (hg : Mono g σ) (hh : Mono h τ) : Mono (g * h) (σ * τ) := by
  intro j
  change Pivot _ (σ (τ j)) _
  refine ⟨?_, ?_, ?_⟩
  · rw [mono_left hg]
    exact mul_ne_zero (hg _).1 (hh _).1
  · intro a ha
    rw [mono_right hh, (hg _).2.1 a ha, zero_mul]
  · intro b hb
    rw [mono_left hg, (hh _).2.2 b hb, mul_zero]

private lemma conj_upper (hg : Mono g σ) (a : SL(n, F)) (hd : ∀ i, a.val i i = 1)
    (hz : ∀ i j, σ j < σ i → a.val i j = 0) : g * a * g⁻¹ ∈ U n F := by
  intro i j hji
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  apply mul_right_cancel₀ (hg j).1
  rw [← mono_right hg, inv_mul_cancel_right, mono_left hg]
  rcases hji.eq_or_lt with h | h
  · obtain rfl := σ.injective h
    rw [hd, ite_eq_left rfl, mul_one, one_mul]
  · rw [hz i j h, ite_eq_right h.ne', mul_zero, zero_mul]

variable {i j : Fin n}

omit [Finite F] in
private lemma tr_entry (h : i ≠ j) (c : F) (u v : Fin n) :
    (transvection h c).val u v = (if u = v then 1 else 0) +
    (if i = u ∧ j = v then c else 0) := by
  rw [transvection_coe, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

/-- Over a finite field, each transvection above the diagonal belongs to the upper unitriangular
subgroup. -/
lemma tr_upper (h : i < j) (c : F) : transvection h.ne c ∈ U n F := by
  intro a b hb
  rw [tr_entry, ite_eq_right (by omega : ¬ (i = a ∧ j = b)), add_zero]

omit [Finite F] in
private lemma swap_monomial (h : i ≠ j) (a : F) (ha : a ≠ 0) :
    Mono (transvection h (-a⁻¹) * transvection h.symm a * transvection h (-a⁻¹))
      (Equiv.swap i j) := by
  let T := transvection h (-a⁻¹) * transvection h.symm a * transvection h (-a⁻¹)
  have hcol (r : Fin n) : T.val r i = if r = j then a else 0 := by
    change ((Matrix.transvection i j (-a⁻¹) * Matrix.transvection j i a) *
      Matrix.transvection i j (-a⁻¹)) r i = _
    rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ h, Matrix.mul_transvection_apply_same]
    by_cases he : r = j
    · subst r; simp [Matrix.transvection, h, h.symm]
    by_cases hr : r = i
    · subst r; simp [Matrix.transvection, h, h.symm, ha]
    simp [Matrix.transvection, h.symm, hr, he, Ne.symm hr]
  have hcol' (r : Fin n) : T.val r j = if r = i then -a⁻¹ else 0 := by
    change ((Matrix.transvection i j (-a⁻¹) * Matrix.transvection j i a) *
      Matrix.transvection i j (-a⁻¹)) r j = _
    rw [Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_of_ne _ _ _ _ h.symm,
      Matrix.mul_transvection_apply_same]
    by_cases he : r = j
    · subst r; simp [Matrix.transvection, h, h.symm, ha]
    by_cases hr : r = i
    · subst r; simp [Matrix.transvection, h, h.symm, ha]
    simp [Matrix.transvection, h.symm, hr, he, Ne.symm hr]
  have hz (r k : Fin n) : T.val r k ≠ 0 ↔ r = Equiv.swap i j k := by
    by_cases hk : k = i
    · subst k; rw [hcol]; simp [ha]
    by_cases hl : k = j
    · subst k; rw [hcol']; simp [ha]
    change ((Matrix.transvection i j (-a⁻¹) * Matrix.transvection j i a) *
      Matrix.transvection i j (-a⁻¹)) r k ≠ 0 ↔ _
    rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl,
      Matrix.mul_transvection_apply_of_ne _ _ _ _ hk, Equiv.swap_apply_of_ne_of_ne hk hl]
    simp [Matrix.transvection, Matrix.one_apply, Ne.symm hl]
  intro k
  exact ⟨(hz _ _).mpr rfl, fun r hr => Classical.byContradiction fun h' => hr ((hz _ _).mp h'),
    fun s hs => Classical.byContradiction fun h' => hs ((Equiv.swap i j).injective
      ((hz _ _).mp h').symm)⟩

omit [Finite F] in
/-- Right multiplication by a transvection changes just the target column. -/
lemma entry_tr_right (a : SL(n, F)) (h : i ≠ j) (c : F) (u v : Fin n) :
    (a * transvection h c).val u v = a.val u v + (if v = j then c * a.val u i else 0) := by
  change (a.val * Matrix.transvection i j c) u v = _
  by_cases hv : v = j
  · subst v; rw [Matrix.mul_transvection_apply_same, ite_eq_left rfl]
  rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hv, ite_eq_right hv, add_zero]

omit [Finite F] in
private lemma entry_tr_left (a : SL(n, F)) (h : i ≠ j) (c : F) (u v : Fin n) :
    (transvection h c * a).val u v = a.val u v + (if u = i then c * a.val j v else 0) := by
  change (Matrix.transvection i j c * a.val) u v = _
  by_cases hu : u = i
  · subst u; rw [Matrix.transvection_mul_apply_same, ite_eq_left rfl]
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hu, ite_eq_right hu, add_zero]

private lemma adjust_swap (hij : i < j) (hadj : j.val = i.val + 1)
    {s : SL(n, F)} (hs : Mono s (Equiv.swap i j)) (u : U n F) (t : F) :
    let A := s * u.val * s⁻¹
    ∃ b : U n F, u.val * s⁻¹ * transvection hij.ne.symm t =
      s⁻¹ * transvection hij.ne.symm (t + A.val j i) * b.val := by
  intro A
  let σ := Equiv.swap i j
  have hA (r l : Fin n) (hr : σ l ≤ σ r) :
      A.val r l = if r = l then 1 else 0 := by
    have hsr : σ (σ r) = r := Equiv.swap_apply_self _ _ _
    have hsl : σ (σ l) = l := Equiv.swap_apply_self _ _ _
    have he := mono_right hs A r (σ l)
    change (A * s).val r (σ l) = A.val r (σ (σ l)) * s.val (σ (σ l)) (σ l) at he
    rw [hsl, show A * s = s * u.val from inv_mul_cancel_right _ _, ← hsr,
      mono_left hs, u.2 (σ r) (σ l) hr, hsr] at he
    have heval : s.val (σ (σ l)) (σ l) ≠ 0 := (hs (σ l)).1
    rw [hsl] at heval
    apply mul_right_cancel₀ heval
    rw [← he]
    by_cases h : r = l
    · subst l; simp
    simp [σ, h]
  have hdiag (r : Fin n) : A.val r r = 1 := (hA r r le_rfl).trans (ite_eq_left rfl)
  have hz (r l : Fin n) (h : l < r) (hne : r ≠ j ∨ l ≠ i) : A.val r l = 0 := by
    apply (hA r l _).trans (ite_eq_right h.ne')
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have h0 : A.val i j = 0 := by
    apply (hA i j _).trans (ite_eq_right hij.ne)
    simpa [σ] using hij.le
  let B := transvection hij.ne.symm (-(t + A.val j i)) * (A * transvection hij.ne.symm t)
  have hB : B ∈ U n F := by
    intro r l hlr
    unfold B
    rw [entry_tr_left, entry_tr_right, entry_tr_right]
    rcases hlr.eq_or_lt with he | hlt
    · subst l
      by_cases hr : r = i
      · subst r; simp [hdiag, h0, hij.ne]
      by_cases hr' : r = j
      · subst r; simp [hdiag, h0, hij.ne']
      simp [hdiag, hr, hr']
    rw [ite_eq_right hlt.ne']
    by_cases hr : r = j
    · subst r
      by_cases hl : l = i
      · subst l; simp [hdiag, h0]; ring
      have hli : l < i := by omega
      simp [hl, hz j l hlt (Or.inr hl), hz i l hli (Or.inl hij.ne)]
    rw [ite_eq_right hr, hz r l hlt (Or.inl hr)]
    by_cases hl : l = i
    · subst l
      have hjr : j < r := by omega
      simp [hz r j hjr (Or.inl hr)]
    simp [hl]
  refine ⟨⟨B, hB⟩, ?_⟩
  change _ = s⁻¹ * transvection hij.ne.symm (t + A.val j i) * B
  unfold B
  rw [mul_assoc s⁻¹, ← mul_assoc (transvection hij.ne.symm (t + A.val j i)),
    transvection_mul_neg, one_mul]
  unfold A
  group

private noncomputable def shift [Fintype F] (f : SL(n, F) → ZMod p) (s : SL(n, F)) (h : i < j)
    (a : SL(n, F)) : ZMod p := ∑ t : F, f (a * s⁻¹ * transvection h.ne.symm t)

private lemma shift_bi [Fintype F] {f : SL(n, F) → ZMod p} (hf : Bi f)
    (h : i < j) (hadj : j.val = i.val + 1)
    {s : SL(n, F)} (hs : Mono s (Equiv.swap i j)) : Bi (shift f s h) := by
  intro l u a
  apply Fintype.sum_equiv (Equiv.addRight ((s * u.val * s⁻¹).val j i))
  intro t
  obtain ⟨b,hb⟩ := adjust_swap h hadj hs u t
  calc
    _ = f (l.val * a * (u.val * s⁻¹ * transvection h.ne.symm t)) := by simp only [mul_assoc]
    _ = _ := by
      rw [hb]
      simpa only [mul_assoc, Equiv.coe_addRight] using
        hf l b (a * s⁻¹ * transvection h.ne.symm (t + (s * u.val * s⁻¹).val j i))

omit [Finite F] in
private lemma shift_detects [Fintype F] {f : SL(n, F) → ZMod p} (hf : Detects p f)
    (h : i < j) (s : SL(n, F)) : Detects p (shift f s h) := by
  intro x hx a b
  unfold shift
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by
    simpa only [mul_assoc] using hf x hx a (b * s⁻¹ * transvection h.ne.symm t)

/-- A strictly decreasing measure for adjacent ascents of a permutation. -/
def score (σ : Equiv.Perm (Fin n)) := ∑ i, i.val * (σ i).val

/-- Swapping an ascent strictly decreases the score. -/
lemma score_swap (h : i < j) (hσ : σ i < σ j) :
    score (σ * Equiv.swap i j) < score σ := by
  classical
  unfold score
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨h.ne', Finset.mem_univ _⟩
  have he : (∑ k ∈ S.erase j, k.val * ((σ * Equiv.swap i j) k).val) =
      ∑ k ∈ S.erase j, k.val * (σ k).val := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hki).1 hkj]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun i => i.val * (σ i).val) (Finset.mem_univ i),
    ← Finset.add_sum_erase S _ hj, ← Finset.add_sum_erase S (fun i => i.val * (σ i).val) hj,
    he, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hx : i.val < j.val := h
  have hy : (σ i).val < (σ j).val := hσ
  nlinarith

section Hecke

open Matrix.SpecialLinearGroup

/-- A product of three transvections representing a weighted swap at nonzero parameter. -/
noncomputable def Weyl (h : i < j) (t : F) : SL(n, F) :=
  transvection h.ne (-t⁻¹) * transvection h.ne.symm t * transvection h.ne (-t⁻¹)

/-- A signed swap of two coordinates. -/
noncomputable def simple (F : Type) [Field F] (h : i < j) : SL(n, F) := Weyl h 1

/-- The one-parameter diagonal subgroup on a pair of coordinates, evaluated at a unit. -/
noncomputable abbrev tor (h : i < j) (a : Fˣ) : SL(n, F) := diag2n h.ne a.val a.ne_zero

omit [Finite F] in
/-- The signed swap has the transposition as its pivot permutation. -/
lemma mono_simple (h : i < j) : Mono (simple F h) (Equiv.swap i j) :=
  swap_monomial _ _ one_ne_zero

omit [Finite F] in
/-- The root torus has diagonal pivots. -/
lemma mono_tor (h : i < j) (a : Fˣ) : Mono (tor h a) 1 := by
  intro k
  change Pivot _ k _
  refine ⟨?_, ?_, ?_⟩
  · simp [tor, diag2n_coe]; split_ifs <;> simp
  · intro r hr; simp [tor, diag2n_coe, hr]
  intro s hs; simp [tor, diag2n_coe, hs.symm]

omit [Finite F] in
private lemma tor_mul (h : i < j) (a b : Fˣ) : tor h a * tor h b = tor h (a * b) := by
  apply Subtype.ext
  unfold tor
  rw [coe_mul, diag2n_coe, diag2n_coe, diag2n_coe, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp [mul_comm]

omit [Finite F] in
private lemma Weyl_apply (h : i < j) (t : F) (ht : t ≠ 0) (r k : Fin n) :
    (Weyl h t).val r k = if k = i then (if r = j then t else 0) else
      if k = j then (if r = i then -t⁻¹ else 0) else if r = k then 1 else 0 := by
  unfold Weyl
  rw [entry_tr_right, entry_tr_right, entry_tr_right]
  simp only [tr_entry]
  by_cases hk : k = i
  · subst k
    by_cases hr : r = i
    · subst r; simp [h.ne, h.ne', ht]
    by_cases hr' : r = j
    · subst r; simp [h.ne, h.ne']
    simp [hr, hr', Ne.symm hr, h.ne, h.ne']
  by_cases hk' : k = j
  · subst k
    by_cases hr : r = i
    · subst r; simp [h.ne, h.ne', ht]
    by_cases hr' : r = j
    · subst r; simp [h.ne, h.ne', ht]
    simp [hr, hr', Ne.symm hr, h.ne']
  simp [hk, hk', Ne.symm hk']

omit [Finite F] in
/-- A signed swap times a torus element gives the weighted swap. -/
lemma simple_tor (h : i < j) (a : Fˣ) : simple F h * tor h a = Weyl h a.val := by
  apply Subtype.ext
  ext r k
  rw [mono_right (mono_tor h a), simple, Weyl_apply h _ one_ne_zero, Weyl_apply h _ a.ne_zero]
  simp only [Equiv.Perm.one_apply, tor, diag2n_coe, Matrix.diagonal_apply_eq]
  split_ifs <;> simp_all; rfl

private lemma move_root {f : SL(n, F) → ZMod p} (hf : Bi f) (hg : Mono g σ)
    (h : i ≠ j) (hσ : σ i < σ j) (t : F) (b : SL(n, F)) :
    f (g * transvection h t * b) = f (g * b) := by
  let a := transvection h t
  have hl : g * a * g⁻¹ ∈ U n F := by
    apply conj_upper hg
    · intro r
      unfold a
      rw [tr_entry, ite_eq_left rfl, ite_eq_right (show ¬ (i = r ∧ j = r) from
        fun ⟨e,e'⟩ => h (e.trans e'.symm)), add_zero]
    intro r l hrl
    unfold a
    have hr : r ≠ l := fun he => by subst l; exact hrl.false
    have hl' : ¬ (i = r ∧ j = l) := by
      rintro ⟨rfl,rfl⟩
      exact hσ.not_gt hrl
    rw [tr_entry, ite_eq_right hr, ite_eq_right hl', add_zero]
  have he := hf ⟨_, hl⟩ 1 (g * b)
  change f (g * a * g⁻¹ * (g * b) * 1) = _ at he
  rwa [mul_one, mul_assoc (g * a), inv_mul_cancel_left] at he

omit [Finite F] in
/-- Inverting a monomial matrix inverts the pivot permutation. -/
lemma mono_inv (hg : Mono g σ) : Mono g⁻¹ σ⁻¹ := by
  intro k
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [show σ⁻¹ (σ k) = k from σ.symm_apply_apply k]
  have hh (a b : Fin n) : g.val (σ a) a * g⁻¹.val a b = if σ a = b then 1 else 0 := by
    rw [← mono_left hg, mul_inv_cancel, coe_one, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h := hh k (σ k)
    simp [he] at h
  · intro r hr
    exact (mul_eq_zero.mp ((hh r (σ k)).trans
      (ite_eq_right (fun h => hr (σ.injective h))))).resolve_left (hg r).1
  intro l hl
  exact (mul_eq_zero.mp ((hh k l).trans (ite_eq_right hl.symm))).resolve_left (hg k).1

variable [Fintype F]

private noncomputable def project (h : i < j) (f : SL(n, F) → ZMod p) (a : SL(n, F)) : ZMod p :=
  by classical exact ∑ t : Fˣ, f (a * tor h t)

private lemma shift_desc (h : i < j) {f : SL(n, F) → ZMod p} (hf : Bi f) (hg : Mono g σ)
    (hσ : σ j < σ i) : shift f (simple F h) h g =
      f (g * (simple F h)⁻¹) + project h f g := by
  classical
  let a := g * (simple F h)⁻¹
  have ha := mono_mul hg (mono_inv (mono_simple (F := F) h))
  have hi : (σ * (Equiv.swap i j)⁻¹) i < (σ * (Equiv.swap i j)⁻¹) j := by simpa
  have he (t : Fˣ) : f (a * transvection h.ne.symm t.val) = f (g * tor h t) := by
    let u := transvection h.ne (-t.val⁻¹)
    let b := transvection h.ne.symm t.val
    have h₀ : f (a * b * u) = f (a * b) := by
      simpa only [Subgroup.coe_one, one_mul] using hf 1 ⟨_, tr_upper h (-t.val⁻¹)⟩ (a * b)
    calc
      _ = f (a * b * u) := h₀.symm
      _ = f (a * u * (b * u)) := by
        rw [mul_assoc a b]
        exact (move_root hf ha h.ne hi (-t.val⁻¹) (b * u)).symm
      _ = f (a * Weyl h t.val) := by unfold Weyl; simp only [u, b, mul_assoc]
      _ = _ := by rw [← simple_tor]; unfold a; group
  unfold shift project
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), transvection_coeff_zero, mul_one]
  congr 1
  symm
  apply Finset.sum_bij (fun t _ => t.val)
  · intro t _; simp [t.ne_zero]
  · intro t _ u _ ht; exact Units.ext ht
  · intro t ht
    exact ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩
  intro t _; exact (he t).symm

private lemma shift_asc [Fact p.Prime] {k : ℕ} (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (h : i < j) {f : SL(n, F) → ZMod p} (hf : Bi f) (hg : Mono g σ)
    (hσ : σ i < σ j) : shift f (simple F h) h g = 0 := by
  have ha := mono_mul hg (mono_inv (mono_simple (F := F) h))
  have hi : (σ * (Equiv.swap i j)⁻¹) j < (σ * (Equiv.swap i j)⁻¹) i := by simpa
  have hh (t : F) := move_root hf ha h.ne.symm hi t 1
  simp only [mul_one] at hh
  unfold shift
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hq, nsmul_eq_mul,
    Nat.cast_pow, ZMod.natCast_self, zero_pow hk.ne', zero_mul]

omit [Finite F] [Fintype F] in
private lemma tor_comm {a b : Fin n} (h : i < j) (k : a < b) (s t : Fˣ) :
    tor h s * tor k t = tor k t * tor h s := by
  apply Subtype.ext
  unfold tor
  rw [coe_mul, coe_mul, diag2n_coe, diag2n_coe, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  exact mul_comm _ _

private lemma project_bi (h : i < j) {f : SL(n, F) → ZMod p} (hf : Bi f) : Bi (project h f) := by
  classical
  intro l r g
  unfold project
  apply Finset.sum_congr rfl
  intro t _
  have hm : Mono (tor h t)⁻¹ (1 : Equiv.Perm (Fin n)) := by
    simpa only [inv_one] using mono_inv (mono_tor h t)
  have hh : (tor h t)⁻¹ * r.val * tor h t ∈ U n F := by
    have hcon := conj_upper hm r.val
    rw [inv_inv] at hcon
    apply hcon
    · intro a; exact (r.2 a a le_rfl).trans (ite_eq_left rfl)
    intro a b hab
    exact (r.2 a b (show b < a from hab).le).trans (ite_eq_right (ne_of_gt (show b < a from hab)))
  have he := hf l ⟨_,hh⟩ (g * tor h t)
  simpa only [mul_assoc, mul_inv_cancel_left] using he

omit [Finite F] in
private lemma project_detects (h : i < j) {f : SL(n, F) → ZMod p} (hf : Detects p f) :
    Detects p (project h f) := by
  intro x hx a b
  unfold project
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by simpa only [mul_assoc] using hf x hx a (b * tor h t)

/-- Right invariance under a specified root torus. -/
def Stable (f : SL(n, F) → ZMod p) (h : i < j) := ∀ g a, f (g * tor h a) = f g

omit [Finite F] in
private lemma stable_project (h : i < j) (f : SL(n, F) → ZMod p) : Stable (project h f) h := by
  classical
  intro g a
  unfold project
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro b
  rw [mul_assoc, tor_mul]
  rfl

omit [Finite F] in
private lemma stable_pass {a b : Fin n} (h : i < j) (k : a < b) {f : SL(n, F) → ZMod p}
    (hf : Stable f k) : Stable (project h f) k := by
  intro g t
  unfold project
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc, tor_comm, ← mul_assoc, hf]

omit [Finite F] in
private lemma project_stable [Fact p.Prime] {k : ℕ} (hq : Nat.card F = p ^ k) (hk : 0 < k)
    {f : SL(n, F) → ZMod p} {h : i < j} (hf : Stable f h) : project h f = -f := by
  classical
  funext g
  unfold project
  unfold Stable at hf
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_units,
    hq, nsmul_eq_mul, Pi.neg_apply]
  rw [Nat.cast_sub (show 1 ≤ p ^ k from pow_pos (Fact.out : p.Prime).pos _), Nat.cast_pow,
    ZMod.natCast_self, zero_pow hk.ne', Nat.cast_one, zero_sub, neg_one_mul]

private noncomputable def index (σ : Equiv.Perm (Fin n)) := (Fintype.equivFin _ σ).val
private noncomputable def level (σ : Equiv.Perm (Fin n)) :=
  score σ * Fintype.card (Equiv.Perm (Fin n)) + index σ

private lemma level_lt (h : score σ < score τ) : level σ < level τ := by
  have hb : index σ < Fintype.card (Equiv.Perm (Fin n)) := (Fintype.equivFin _ σ).isLt
  have ht := Nat.mul_le_mul_right (Fintype.card (Equiv.Perm (Fin n))) h
  rw [Nat.succ_mul] at ht
  unfold level
  omega

private lemma level_inj (h : level σ = level τ) : σ = τ := by
  rcases lt_trichotomy (score σ) (score τ) with he | he | he
  · exact False.elim ((level_lt he).ne h)
  · unfold level at h
    rw [he] at h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
  exact False.elim ((level_lt he).ne h.symm)

private structure Layer (m : ℕ) (f : SL(n, F) → ZMod p) : Prop where
  bi : Bi f
  det : Detects p f
  cut : ∀ (g : SL(n, F)) (σ : Equiv.Perm (Fin n)), Mono g σ → m < level σ → f g = 0

variable {m : ℕ} {f d : SL(n, F) → ZMod p}

omit [Fintype F] in
private lemma Layer.sub (hf : Layer m f) (hd : Layer m d) : Layer m (f - d) where
  bi := fun l r g => by simp only [Pi.sub_apply, hf.bi l r g, hd.bi l r g]
  det := fun x hx a b => by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf.det x hx, hd.det x hx, sub_zero]
  cut := fun g σ hg h => by simp only [Pi.sub_apply, hf.cut g σ hg h, hd.cut g σ hg h, sub_zero]

private lemma Layer.project (hf : Layer m f) (h : i < j) : Layer m (project h f) where
  bi := project_bi h hf.bi
  det := project_detects h hf.det
  cut := by
    intro g σ hg hh
    unfold Flags.project
    apply Finset.sum_eq_zero
    intro a _
    exact hf.cut _ _ (mono_mul hg (mono_tor h a)) (by rwa [mul_one])

private lemma lower_score {i j : Fin n} (h : i < j) (hσ : σ j < σ i) :
    level σ < level (σ * (Equiv.swap i j)⁻¹) := by
  have hi : (σ * (Equiv.swap i j)⁻¹) i < (σ * (Equiv.swap i j)⁻¹) j := by simpa
  simpa only [inv_mul_cancel_right] using level_lt (score_swap h hi)

private lemma Layer.shift [Fact p.Prime] {k : ℕ} (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (hf : Layer m f) (h : i < j) (ha : j.val = i.val + 1) :
    Layer m (shift f (simple F h) h) where
  bi := shift_bi hf.bi h ha (mono_simple h)
  det := shift_detects hf.det h _
  cut := by
    intro g σ hg hlt
    rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hh | hh
    · exact shift_asc hq hk h hf.bi hg hh
    rw [shift_desc h hf.bi hg hh, (hf.project h).cut g σ hg hlt, add_zero]
    exact hf.cut _ _ (mono_mul hg (mono_inv (mono_simple h))) (hlt.trans (lower_score h hh))

private def Lowest (n : ℕ) (F : Type) [Field F] [Finite F] (p m : ℕ) : Prop :=
  ∀ f : SL(n, F) → ZMod p, Layer m f →
    (∀ (g : SL(n, F)) (σ : Equiv.Perm (Fin n)), Mono g σ → level σ = m → f g = 0) → f = 0

omit [Fintype F] in
private lemma lowest_exists (hf : Bi f) (hd : Detects p f) (hne : f ≠ 0) :
    ∃ m, Lowest n F p m ∧ ∃ d : SL(n, F) → ZMod p, Layer m d ∧ d ≠ 0 := by
  classical
  let P (l : ℕ) := ∃ d : SL(n, F) → ZMod p, Layer l d ∧ d ≠ 0
  have hex : ∃ l, P l := by
    refine ⟨Finset.univ.sup (level (n := n)), f, ⟨hf, hd, ?_⟩, hne⟩
    intro g σ _ hl
    exact False.elim (hl.not_ge (Finset.le_sup (f := level) (Finset.mem_univ σ)))
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro d hL hcut
  have hz (a : SL(n, F)) (τ : Equiv.Perm (Fin n)) (ha : Mono a τ) (hτ : Nat.find hex ≤ level τ) :
      d a = 0 := by
    rcases hτ.eq_or_lt with h | h
    · exact hcut a τ ha h.symm
    exact hL.cut a τ ha h
  by_contra hh
  by_cases hzero : Nat.find hex = 0
  · apply hh
    funext a
    obtain ⟨l,r,σ,hg⟩ := monomial a
    exact (hL.bi l r a).symm.trans (hz _ σ hg (by omega))
  have hm : P (Nat.find hex - 1) :=
    ⟨d, ⟨hL.bi, hL.det, fun a τ ha h => hz a τ ha (by omega)⟩, hh⟩
  exact Nat.find_min hex (by omega) hm

private lemma stable_choice [Fact p.Prime] (hex : ∃ d : SL(n, F) → ZMod p, Layer m d ∧ d ≠ 0) :
    ∃ f : SL(n, F) → ZMod p, Layer m f ∧ f ≠ 0 ∧
      ∀ i j : Fin n, ∀ h : i < j, Stable f h ∨ project h f = 0 := by
  classical
  let J := {z : Fin n × Fin n // z.1 < z.2}
  let S (f : SL(n, F) → ZMod p) := (Finset.univ : Finset J).filter fun z => Stable f z.2
  let T := (Set.toFinite {d : SL(n, F) → ZMod p | Layer m d ∧ d ≠ 0}).toFinset
  have ht (d : SL(n, F) → ZMod p) : d ∈ T ↔ Layer m d ∧ d ≠ 0 := by simp [T]
  obtain ⟨d,hd⟩ := hex
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image T (fun f => (S f).card) ⟨d, (ht d).mpr hd⟩
  obtain ⟨hL,hne⟩ := (ht _).mp hf
  refine ⟨f, hL, hne, ?_⟩
  intro i j h
  by_cases hz : project h f = 0
  · exact Or.inr hz
  left
  have hle : S f ⊆ S (project h f) := by
    intro z hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable_pass h z.2 (Finset.mem_filter.mp hmem).2⟩
  have he := Finset.eq_of_subset_of_card_le hle (hmax _ ((ht _).mpr ⟨hL.project h, hz⟩))
  let z : J := ⟨(i,j),h⟩
  have hz' : z ∈ S (project h f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable_project h f⟩
  rw [← he] at hz'
  exact (Finset.mem_filter.mp hz').2

private lemma lowest_shift [Fact p.Prime] {k : ℕ} (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (hmin : Lowest n F p m) (hL : Layer m f) (hg : Mono g σ) (hσ : level σ = m)
    (h : i < j) (ha : j.val = i.val + 1) :
    shift f (simple F h) h = 0 ∨ shift f (simple F h) h = project h f := by
  have hLs := hL.shift hq hk h ha
  rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hlt | hlt
  · left
    apply hmin _ hLs
    intro a τ hat hτ
    obtain rfl := level_inj (hτ.trans hσ.symm)
    exact shift_asc hq hk h hL.bi hat hlt
  right
  apply sub_eq_zero.mp
  apply hmin _ (hLs.sub (hL.project h))
  intro a τ hat hτ
  obtain rfl := level_inj (hτ.trans hσ.symm)
  rw [Pi.sub_apply, shift_desc h hL.bi hat hlt,
    hL.cut _ _ (mono_mul hat (mono_inv (mono_simple h))) (by rw [← hτ]; exact lower_score h hlt),
    zero_add, sub_self]

omit [Finite F] [Fintype F] in
private lemma simple_inv (h : i < j) : (simple F h)⁻¹ = simple F h * tor h (-1) := by
  rw [simple_tor]
  simp [simple, Weyl, mul_inv_rev, transvection_inv, mul_assoc]

omit [Finite F] [Fintype F] in
private lemma simple_inv_transpose (h : i < j) :
    Matrix.SpecialLinearGroup.transpose (simple F h)⁻¹ = simple F h := by
  rw [simple_inv, simple_tor]
  apply Subtype.ext
  ext a b
  change (Weyl h (-1 : F)).val b a = (Weyl h (1 : F)).val a b
  rw [Weyl_apply h _ (neg_ne_zero.mpr one_ne_zero), Weyl_apply h _ one_ne_zero]
  simp only [inv_neg, inv_one, neg_neg]
  split_ifs <;> grind

omit [Finite F] [Fintype F] in
/-- `Matrix.transpose_mul` in the special linear group. -/
lemma tr_mul (a b : SL(n, F)) :
    transpose (a * b) = transpose b * transpose a := Subtype.ext (Matrix.transpose_mul _ _)

omit [Finite F] [Fintype F] in
private lemma tr_mono (hg : Mono g σ) : Mono (transpose g) σ⁻¹ := by
  intro a
  obtain ⟨a, rfl⟩ := σ.surjective a
  rw [show σ⁻¹ (σ a) = a from σ.symm_apply_apply a]
  exact ⟨(hg a).1, (hg a).2.2, (hg a).2.1⟩

omit [Finite F] [Fintype F] in
private lemma diag_transpose (hg : Mono g 1) : transpose g = g := by
  apply Subtype.ext
  ext a b
  change g.val b a = g.val a b
  by_cases h : a = b
  · subst b; rfl
  exact ((hg a).2.1 b (Ne.symm h)).trans ((hg b).2.1 a h).symm

omit [Finite F] [Fintype F] in
private lemma diag_simple (hg : Mono g 1) (h : i < j) :
    ∃ t : Fˣ, simple F h * g = g * simple F h * tor h t := by
  have ha : g.val i i ≠ 0 := (hg i).1
  have hb : g.val j j ≠ 0 := (hg j).1
  let t := Units.mk0 (g.val i i / g.val j j) (div_ne_zero ha hb)
  refine ⟨t, ?_⟩
  rw [mul_assoc, simple_tor]
  apply Subtype.ext
  ext a b
  have hl : (g * Weyl h t.val).val a b = g.val a a * (Weyl h t.val).val a b :=
    mono_left hg _ a b
  rw [mono_right hg, hl]
  change (simple F h).val a b * g.val b b = g.val a a * (Weyl h t.val).val a b
  rw [simple, Weyl_apply _ _ one_ne_zero, Weyl_apply _ _ t.ne_zero]
  have htv : t.val = g.val i i / g.val j j := rfl
  rw [htv]
  split_ifs <;> subst_vars <;> simp <;> field_simp

/-- A nonzero value on a monomial matrix with an adjacent ascent forces right torus invariance
everywhere and signed-swap invariance on monomial matrices. -/
def Rule (f : SL(n, F) → ZMod p) : Prop :=
  ∀ i j : Fin n, ∀ h : i < j, j.val = i.val + 1 →
    ∀ (g : SL(n, F)) (σ : Equiv.Perm (Fin n)), Mono g σ → σ i < σ j → f g ≠ 0 →
      Stable f h ∧ ∀ (a : SL(n, F)) (τ : Equiv.Perm (Fin n)), Mono a τ → f (a * simple F h) = f a

omit [Fintype F] in
/-- Over a field of size `p ^ k` with `p` prime and `k > 0`, a nonzero bi-invariant solution of
`Detects p` gives one satisfying the descent rule. -/
lemma rule_exists [Fact p.Prime] {k : ℕ} (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (hf : Bi f) (hd : Detects p f) (hne : f ≠ 0) :
    ∃ d : SL(n, F) → ZMod p, Bi d ∧ Detects p d ∧ d ≠ 0 ∧ Rule d := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨m, hmin, hne'⟩ := lowest_exists hf hd hne
  obtain ⟨d,hL,hnd,ht⟩ := stable_choice hne'
  have hex : ∃ (a : SL(n, F)) (τ : Equiv.Perm (Fin n)), Mono a τ ∧ level τ = m ∧ d a ≠ 0 := by
    by_contra! h
    exact hnd (hmin d hL h)
  obtain ⟨a,τ,ha,hτ,_⟩ := hex
  refine ⟨d, hL.bi, hL.det, hnd, ?_⟩
  intro i j h hij g σ hg hσ h₀
  let w := g * simple F h
  have hw := mono_mul hg (mono_simple (F := F) h)
  have hh : (σ * Equiv.swap i j) j < (σ * Equiv.swap i j) i := by simpa
  have he := shift_desc h hL.bi hw hh
  rw [mul_inv_cancel_right] at he
  rcases lowest_shift hq hk hmin hL ha hτ h hij with hsh | hsh
  · rw [hsh, Pi.zero_apply] at he
    rcases ht i j h with hs | hz
    · refine ⟨hs, ?_⟩
      intro b φ hb
      rcases lt_or_gt_of_ne (φ.injective.ne h.ne) with hlt | hlt
      · have hl : (φ * Equiv.swap i j) j < (φ * Equiv.swap i j) i := by simpa
        have h' := shift_desc h hL.bi (mono_mul hb (mono_simple h)) hl
        rw [hsh, Pi.zero_apply, project_stable hq hk hs, Pi.neg_apply, mul_inv_cancel_right,
          ← sub_eq_add_neg] at h'
        exact (sub_eq_zero.mp h'.symm).symm
      have h' := shift_desc h hL.bi hb hlt
      rw [hsh, Pi.zero_apply, project_stable hq hk hs, Pi.neg_apply, simple_inv, ← mul_assoc,
        hs _ _, ← sub_eq_add_neg] at h'
      exact sub_eq_zero.mp h'.symm
    rw [hz, Pi.zero_apply, add_zero] at he
    exact False.elim (h₀ he.symm)
  rw [hsh] at he
  exact False.elim (h₀ (add_right_cancel (he.symm.trans (zero_add _).symm)))

omit [Finite F] [Fintype F] in
/-- Reversal or an adjacent ascent, by `Fin.strictAnti_iff_succ_lt`. -/
lemma asc_or_reverse (σ : Equiv.Perm (Fin n)) : StrictAnti σ ∨
    ∃ i j : Fin n, i < j ∧ j.val = i.val + 1 ∧ σ i < σ j := by
  cases n with
  | zero => exact .inl fun i => i.elim0
  | succ n =>
    by_contra! h
    exact h.1 (Fin.strictAnti_iff_succ_lt.mpr fun i =>
      (h.2 i.castSucc i.succ i.castSucc_lt_succ rfl).lt_of_ne
        (σ.injective.ne i.castSucc_lt_succ.ne'))

omit [Finite F] [Fintype F] in
/-- Uniqueness of reversal on `Fin n`, by `StrictMono.range_inj_of_wellFoundedLT`. -/
lemma reverse_unique (hs : StrictAnti σ) (ht : StrictAnti τ) : σ = τ :=
  DFunLike.coe_injective <| (StrictMono.range_inj_of_wellFoundedLT (γ := (Fin n)ᵒᵈ) hs.dual_right
    ht.dual_right).mp (σ.surjective.range_eq.trans τ.surjective.range_eq.symm)

omit [Finite F] [Fintype F] in
/-- Under `Rule`, a nonzero value on a monomial matrix descends to a reversing permutation,
preserving the value and a diagonal identity. -/
lemma descend_rule (hf : Rule f) (hg : Mono g σ) (hne : f g ≠ 0) :
    ∃ (a : SL(n, F)) (τ : Equiv.Perm (Fin n)), Mono a τ ∧ StrictAnti τ ∧ f a = f g ∧
      ∀ (y D : SL(n, F)) (ρ : Equiv.Perm (Fin n)), Mono y ρ → Mono D 1 →
        f (y * transpose (a⁻¹ * g) * D) = f (y * D) := by
  induction hs : score σ using Nat.strong_induction_on generalizing g σ with
  | ind l ih =>
    rcases asc_or_reverse σ with ht | ⟨i,j,h,hij,hσ⟩
    · refine ⟨g, σ, hg, ht, rfl, ?_⟩
      intro y D ρ _ _
      rw [inv_mul_cancel, show transpose (1 : SL(n, F)) = 1 from Subtype.ext Matrix.transpose_one,
        mul_one]
    obtain ⟨hst,hsw⟩ := hf i j h hij g σ hg hσ hne
    have he := hsw g σ hg
    have hshort : score (σ * Equiv.swap i j) < l := hs ▸ score_swap h hσ
    have he' : f (g * simple F h) ≠ 0 := he ▸ hne
    obtain ⟨a,τ,ha,hτ,ha',hr⟩ := ih _ hshort (mono_mul hg (mono_simple h)) he' rfl
    refine ⟨a,τ,ha,hτ,ha'.trans he,?_⟩
    intro y D ρ hy hD
    have hfactor : a⁻¹ * g = a⁻¹ * (g * simple F h) * (simple F h)⁻¹ := by group
    rw [hfactor, tr_mul, simple_inv_transpose, ← mul_assoc y,
      hr _ _ _ (mono_mul hy (mono_simple h)) hD]
    obtain ⟨t, ht⟩ := diag_simple hD h
    rw [mul_assoc, ht, ← mul_assoc y, hst _ _, ← mul_assoc,
      hsw _ _ (mono_mul hy hD)]

omit [Finite F] [Fintype F] in
private lemma mono_symm_nonzero (hf : Rule f) {a : SL(n, F)} (ha : Mono a τ) (hτ : StrictAnti τ)
    (hg : Mono g σ) (hne : f (a * g) ≠ 0) : f (a * transpose g) = f (a * g) := by
  obtain ⟨b,δ,hb,hδ,he,hr⟩ := descend_rule hf (mono_mul ha hg) hne
  obtain rfl := reverse_unique hτ hδ
  let D := a⁻¹ * b
  have hD : Mono D 1 := by simpa using mono_mul (mono_inv ha) hb
  have ht : g = D * (b⁻¹ * (a * g)) := by unfold D; group
  calc
    _ = f (a * transpose (D * (b⁻¹ * (a * g)))) := congrArg (fun u => f (a * transpose u)) ht
    _ = f (a * D) := by rw [tr_mul, diag_transpose hD, ← mul_assoc, hr a D _ ha hD]
    _ = _ := by unfold D; rwa [mul_inv_cancel_left]

omit [Fintype F] in
private lemma symm_rule (hf : Rule f) {a : SL(n, F)} (ha : Mono a τ) (hτ : StrictAnti τ)
    (ho : ∀ l r : SL(n, F), Upper l.val.transpose → Upper r.val →
      ∀ g, f (a * (l * g * r)) = f (a * g))
    (g : SL(n, F)) : f (a * transpose g) = f (a * g) := by
  obtain ⟨l,r,σ,hg⟩ := monomial (a * g)
  let b := a⁻¹ * l.val * a
  have hb : Upper b.val.transpose := by
    have hinv : StrictAnti (τ⁻¹ : Equiv.Perm (Fin n)) := by
      intro i j h
      apply hτ.lt_iff_gt.mp
      simpa using h
    intro i j hji
    obtain ⟨i, rfl⟩ := τ.symm.surjective i
    obtain ⟨j, rfl⟩ := τ.symm.surjective j
    have hij := hinv.le_iff_ge.mp hji
    have he := mono_right (mono_inv ha) b (τ⁻¹ j) i
    rw [show b * a⁻¹ = a⁻¹ * l.val from mul_inv_cancel_right _ _, mono_left (mono_inv ha),
      l.2 j i hij] at he
    change b.val (τ⁻¹ j) (τ⁻¹ i) = if τ⁻¹ i = τ⁻¹ j then 1 else 0
    apply mul_right_cancel₀ ((mono_inv ha i).1)
    rw [← he]
    by_cases h : i = j
    · subst j; simp
    simp [h, Ne.symm h]
  let w := b * g * r.val
  have hw : Mono w (τ⁻¹ * σ) := by
    have hww := mono_mul (mono_inv ha) hg
    rw [show a⁻¹ * (l.val * (a * g) * r.val) = w from by unfold w b; group] at hww
    exact hww
  have ht : f (a * transpose w) = f (a * w) := by
    by_cases h : f (a * w) ≠ 0
    · exact mono_symm_nonzero hf ha hτ hw h
    by_cases h' : f (a * transpose w) ≠ 0
    · have heq := mono_symm_nonzero hf ha hτ (tr_mono hw) h'
      exact heq.symm
    exact (not_ne_iff.mp h').trans (not_ne_iff.mp h).symm
  unfold w at ht
  rw [ho b r.val hb r.2, tr_mul, tr_mul, ← mul_assoc (transpose r.val),
    ho (transpose r.val) (transpose b)
      (by rw [coe_transpose, Matrix.transpose_transpose]; exact r.2) hb] at ht
  exact ht

end Hecke
end Cells

/-- Over a field of size `p ^ k` with `p` prime and `k > 0`, it suffices to prove vanishing at the
identity for transpose-symmetric solutions of `Detects p` invariant under lower unitriangular left
and upper unitriangular right multiplication. -/
theorem reduce_symmetric [Fact p.Prime] {k : ℕ}
    (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (ht : ∀ f : SL(n, F) → ZMod p, Detects p f →
      (∀ l r : SL(n, F), Upper l.val.transpose → Upper r.val →
        ∀ g, f (l * g * r) = f g) →
      (∀ g, f (Matrix.SpecialLinearGroup.transpose g) = f g) → f 1 = 0) :
    NormTest (PSL(n, F)) p := by
  classical
  let _ := Fintype.ofFinite F
  apply norm_of_monomial hq
  intro f hf hd g σ hg
  by_contra hne
  obtain ⟨d, hbi, hdet, hnd, hrule⟩ := rule_exists hq hk hf hd
    (fun he => hne (congrFun he g))
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hnd
  obtain ⟨l,r,δ,hb'⟩ := monomial b
  have hne' : d (l.val * b * r.val) ≠ 0 := by rwa [hbi l r]
  obtain ⟨a,τ,ha,hτ,he,_⟩ := descend_rule hrule hb' hne'
  let D (t : SL(n, F)) := d (a * t)
  have hh : Detects p D := by
    intro x hx u v
    simpa only [D, mul_assoc] using hdet x hx (a * u) v
  have ho (u v : SL(n, F)) (hu : Upper u.val.transpose) (hv : Upper v.val) (w : SL(n, F)) :
      D (u * w * v) = D w := by
    have hU : a * u * a⁻¹ ∈ U n F := by
      apply conj_upper ha
      · intro i; exact (hu i i le_rfl).trans (ite_eq_left rfl)
      intro i j h
      have hij : i < j := lt_of_not_ge (fun h' => h.not_ge (hτ.antitone h'))
      exact (hu j i hij.le).trans (ite_eq_right hij.ne')
    have h := hbi ⟨_, hU⟩ ⟨_, hv⟩ (a * w)
    change d (a * u * a⁻¹ * (a * w) * v) = _ at h
    simpa only [D, mul_assoc, inv_mul_cancel_left] using h
  have hz := ht D hh ho (symm_rule hrule ha hτ ho)
  exact hne' (he.symm.trans (by simpa only [D, mul_one] using hz))

end Flags

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
