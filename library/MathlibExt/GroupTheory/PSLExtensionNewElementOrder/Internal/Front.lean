/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PrincipalMinorCube
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Flags

/-!
# Leading principal minors

Leading principal minors do not change under lower unitriangular factors on the left and upper
unitriangular factors on the right. Over a finite field, for a bi-invariant function obeying the
descent rule, the value at an order-reversing monomial matrix times `g` depends only on the minors
of `g` at the rigid cuts, and it vanishes when one of these minors does (`factor_minor`).
-/

public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Flags

open Matrix.SpecialLinearGroup

variable {n p : ℕ} {F : Type} [Field F] {i j k : Fin n}

/-- The leading principal minor ending at coordinate `k`. -/
noncomputable abbrev front (k : Fin n) (g : Matrix (Fin n) (Fin n) F) : F :=
  Matrix.PrincipalMinorCube.minor g (Finset.Iic k)

/-- Compute the leading minor at `k` using the subtype of indices at most `k`. -/
lemma front_eq (k : Fin n) (g : Matrix (Fin n) (Fin n) F) :
    front k g = (g.submatrix (fun u : Set.Iic k => u.val) (fun u : Set.Iic k => u.val)).det := by
  let e : Set.Iic k ≃ ↥(Finset.Iic k) := Equiv.subtypeEquivRight fun _ => by simp
  rw [front, Matrix.PrincipalMinorCube.minor, ← Matrix.det_submatrix_equiv_self e]
  rfl

/-- Every leading principal minor of the identity equals one. -/
lemma front_one (k : Fin n) : front k (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [front_eq, Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]

/-- Transposition leaves leading principal minors unchanged. -/
lemma front_transpose (k : Fin n) (g : Matrix (Fin n) (Fin n) F) :
    front k g.transpose = front k g :=
  Matrix.det_transpose _

/-- Leading minors multiply when the second matrix preserves the coordinate subspace. -/
lemma front_mul {g h : Matrix (Fin n) (Fin n) F} (hh : ∀ i j, k < i → j ≤ k → h i j = 0) :
    front k (g * h) = front k g * front k h := by
  let b : Set.Iic k → Fin n := Subtype.val
  have he : (g*h).submatrix b b = g.submatrix b b * h.submatrix b b := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective b Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro l hl
    have hgt : k < l := lt_of_not_ge fun h => hl ⟨⟨l,h⟩,rfl⟩
    rw [hh l (b j) hgt j.property, mul_zero]
  simp only [front_eq]
  rw [he, Matrix.det_mul]

/-- Right upper unitriangular operations preserve leading minors. -/
lemma front_upper (k : Fin n) (g : Matrix (Fin n) (Fin n) F)
    {u : Matrix (Fin n) (Fin n) F} (hu : Upper u) : front k (g * u) = front k g := by
  have he : front k u = 1 := by
    let b : Set.Iic k → Fin n := Subtype.val
    have ht : (u.submatrix b b).IsUpperTriangular := by
      intro i j h
      exact (hu i.val j.val h.le).trans (ite_eq_right (ne_of_gt (show j.val < i.val from h)))
    rw [front_eq]
    rw [Matrix.det_of_isUpperTriangular ht]
    exact Finset.prod_eq_one fun i _ => (hu i.val i.val le_rfl).trans (ite_eq_left rfl)
  rw [front_mul (h := u) (k := k), he, mul_one]
  intro i j hi hj
  exact (hu i j (hj.trans hi.le)).trans (ite_eq_right (ne_of_gt (hj.trans_lt hi)))

/-- Left lower unitriangular operations preserve leading minors. -/
lemma front_lower (k : Fin n) (g : Matrix (Fin n) (Fin n) F)
    {u : Matrix (Fin n) (Fin n) F} (hu : Upper u.transpose) : front k (u * g) = front k g := by
  rw [← front_transpose, Matrix.transpose_mul, front_upper _ _ hu, front_transpose]

private lemma front_transvection (g : SL(n, F)) (h : i ≠ j) (t : F) (hs : i ≤ k ↔ j ≤ k) :
    front k (g * transvection h t).val = front k g.val := by
  by_cases hj : j ≤ k
  · let b : Set.Iic k → Fin n := Subtype.val
    let r : Set.Iic k := ⟨i,hs.mpr hj⟩
    let s : Set.Iic k := ⟨j,hj⟩
    let M := g.val.submatrix b b
    have he : (g * transvection h t).val.submatrix b b =
        M.updateCol s (fun a => M a s + t • M a r) := by
      ext a c
      rw [Matrix.submatrix_apply, entry_tr_right]
      by_cases hc : c = s
      · subst c; rw [Matrix.updateCol_self, ite_eq_left (show b s = j from rfl)]; rfl
      rw [Matrix.updateCol_ne hc, ite_eq_right (show b c ≠ j from fun h => hc (Subtype.ext h)),
        add_zero]; rfl
    simp only [front_eq]
    rw [he, Matrix.det_updateCol_add_smul_self _ (show s ≠ r from fun he =>
      h (congrArg Subtype.val he.symm))]
  simp only [front_eq]
  apply congrArg Matrix.det
  ext u v
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, entry_tr_right,
    ite_eq_right (show v.val ≠ j from fun h => hj (h ▸ (show v.val ≤ k from v.2))), add_zero]

private lemma front_weyl (g : SL(n, F)) (h : i < j) (ha : j.val = i.val + 1) (t : F) (hk : k ≠ i) :
    front k (g * Weyl h t).val = front k g.val := by
  have hs : i ≤ k ↔ j ≤ k := by omega
  rw [Weyl, ← mul_assoc, ← mul_assoc, front_transvection _ _ _ hs,
    front_transvection _ _ _ hs.symm, front_transvection _ _ _ hs]

private lemma front_tor (g : SL(n, F)) (h : i < j) (ha : j.val = i.val + 1) (t : Fˣ) (hk : k ≠ i) :
    front k (g * tor h t).val = front k g.val := by
  let b := g * (simple F h)⁻¹
  have hb : g = b * simple F h := (inv_mul_cancel_right _ _).symm
  rw [hb, mul_assoc, simple_tor, front_weyl _ _ ha _ hk, simple, front_weyl _ _ ha _ hk]

private lemma front_cross {g : SL(n, F)} {σ : Equiv.Perm (Fin n)} (hg : Mono g σ)
    (i : Fin n) (hc : ∃ k, k ≤ i ∧ i < σ k) : front i g.val = 0 := by
  obtain ⟨k,hk,hki⟩ := hc
  rw [front_eq]
  apply Matrix.det_eq_zero_of_column_eq_zero (⟨k,hk⟩ : Set.Iic i)
  intro l
  exact (hg k).2.1 l.val (ne_of_lt ((show l.val ≤ i from l.property).trans_lt hki))

private lemma bad_front {g : SL(n, F)} {σ : Equiv.Perm (Fin n)} (hg : Mono g σ)
    (h : i < j) (hv : σ j < σ i) : front i g.val = 0 := by
  apply front_cross hg i
  by_contra! hz
  let e (l : Set.Iic i) : Set.Iic i := ⟨σ l.val,hz l l.2⟩
  have he : Function.Injective e := fun _ _ he => Subtype.ext (σ.injective
    (congrArg Subtype.val he))
  obtain ⟨l,hl⟩ := Finite.surjective_of_injective he (⟨σ j,hv.le.trans (hz i le_rfl)⟩ : Set.Iic i)
  have he' : l.val = j := σ.injective (congrArg Subtype.val hl)
  exact h.not_ge (he' ▸ (show l.val ≤ i from l.2))

private lemma front_diag {g : SL(n, F)} (hg : Mono g 1) (k : Fin n) :
    front k g.val = ∏ t : Set.Iic k, g.val t.val t.val := by
  let b : Set.Iic k → Fin n := Subtype.val
  have h : (g.val.submatrix b b).IsUpperTriangular := by
    intro i j h
    exact (hg j.val).2.1 i.val (ne_of_gt (show j.val < i.val from h))
  rw [front_eq]
  exact Matrix.det_of_isUpperTriangular h

/-- The final leading minor of a special linear matrix is one. -/
lemma front_last (g : SL(n, F)) (k : Fin n) (hl : ∀ l, l ≤ k) : front k g.val = 1 := by
  let e : Set.Iic k ≃ Fin n := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun i => ⟨⟨i,hl i⟩,rfl⟩⟩
  rw [front_eq]
  exact (Matrix.det_submatrix_equiv_self e g.val).trans g.2

variable [Finite F] {f : SL(n, F) → ZMod p}

private def FreeAt (f : SL(n, F) → ZMod p) {i j : Fin n} (h : i < j) : Prop :=
  Stable f h ∧ ∀ (a : SL(n, F)) (τ : Equiv.Perm (Fin n)), Mono a τ → f (a * simple F h) = f a

/-- Cuts at which the value can depend on the leading principal minor. -/
def Rigid (f : SL(n, F) → ZMod p) (i : Fin n) : Prop :=
  ∃ j : Fin n, ∃ h : i < j, j.val = i.val + 1 ∧ ¬ FreeAt f h

omit [Finite F] in
private lemma not_rigid {i j : Fin n} (h : i < j) (ha : j.val = i.val + 1) (hf : FreeAt f h) :
    ¬ Rigid f i := by
  rintro ⟨k,hk,hk',hn⟩
  have : k = j := Fin.ext (hk'.trans ha.symm)
  subst k; exact hn hf

omit [Finite F] in
private lemma sort_mono (hf : Rule f) {a : SL(n, F)} {τ : Equiv.Perm (Fin n)} (ha : Mono a τ)
    (ht : StrictAnti τ) {g : SL(n, F)} {σ : Equiv.Perm (Fin n)} (hg : Mono g σ)
    (hgood : f (a * g) ≠ 0 ∨ ∀ i, Rigid f i → front i g.val ≠ 0) :
    ∃ d : SL(n, F), Mono d 1 ∧ f (a * d) = f (a * g) ∧ ∀ i, Rigid f i →
      front i d.val = front i g.val := by
  induction he : score (τ * σ) using Nat.strong_induction_on generalizing g σ with
  | ind m ih =>
    rcases asc_or_reverse (τ * σ) with hr | ⟨i,j,h,hij,hσ⟩
    · have hσ : σ = 1 := mul_left_cancel (show τ * σ = τ * 1 from
        (reverse_unique hr ht).trans (mul_one τ).symm)
      exact ⟨g,hσ ▸ hg,rfl,fun _ _ => rfl⟩
    have hfree : FreeAt f h := by
      rcases hgood with hne | hv
      · exact hf i j h hij (a*g) _ (mono_mul ha hg) hσ hne
      by_contra he
      exact hv i ⟨j,h,hij,he⟩ (bad_front hg h (ht.lt_iff_gt.mp hσ))
    have hm : f (a * (g * simple F h)) = f (a*g) := by
      rw [← mul_assoc]; exact hfree.2 _ _ (mono_mul ha hg)
    have hfr (k) (hk : Rigid f k) : front k (g * simple F h).val = front k g.val :=
      front_weyl g h hij 1 (by rintro rfl; exact not_rigid h hij hfree hk)
    have hd : score (τ * (σ * Equiv.swap i j)) < m := by
      rw [← mul_assoc, ← he]; exact score_swap h hσ
    obtain ⟨d,h₁,h₂,h₃⟩ := ih _ hd (mono_mul hg (mono_simple h)) (by
      rw [hm]; exact hgood.imp_right (fun hv k hk => by rw [hfr k hk]; exact hv k hk)) rfl
    exact ⟨d,h₁,h₂.trans hm,fun k hk => (h₃ k hk).trans (hfr k hk)⟩

omit [Finite F] in
private lemma diag_ne {d e : SL(n, F)} (hd : Mono d 1) (he : Mono e 1) (i : Fin n)
    (hprev : ∀ j < i, d.val j j = e.val j j) (hdiff : d.val i i ≠ e.val i i) :
    front i d.val ≠ front i e.val := by
  classical
  let u : Set.Iic i := ⟨i,Set.mem_Iic.mpr le_rfl⟩
  have hprod : (∏ j ∈ Finset.univ.erase u, d.val j.val j.val) =
      ∏ j ∈ Finset.univ.erase u, e.val j.val j.val := by
    refine Finset.prod_congr rfl fun j hj => hprev _ ?_
    exact lt_of_le_of_ne j.2 (fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h))
  have hne : (∏ j ∈ Finset.univ.erase u, e.val j.val j.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (he j.val).1)
  rw [front_diag hd, front_diag he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ (fun j : Set.Iic i => e.val j.val j.val) (Finset.mem_univ u), hprod]
  exact fun h => hdiff (mul_right_cancel₀ hne h)

omit [Finite F] in
private lemma diag_value {a d e : SL(n, F)} (hd : Mono d 1) (he : Mono e 1)
    (hkey : ∀ i, Rigid f i → front i d.val = front i e.val) : f (a * d) = f (a * e) := by
  classical
  suffices ∀ t : ℕ, ∀ b : SL(n, F), Mono b 1 →
      (∀ i, Rigid f i → front i b.val = front i e.val) →
      (∀ i : Fin n, i.val < n - t → b.val i i = e.val i i) → f (a*b) = f (a*e) by
    exact this n d hd hkey (fun j hj => by omega)
  intro t
  induction t with
  | zero =>
    intro b hb _ h
    have hbe : b = e := by
      apply Subtype.ext; ext i j
      by_cases hij : i = j
      · subst i; exact h j (by omega)
      exact ((hb j).2.1 i hij).trans ((he j).2.1 i hij).symm
    rw [hbe]
  | succ t ih =>
    intro b hb hk hprev
    by_cases hnt : n ≤ t
    · exact ih b hb hk (fun i hi => by omega)
    let i : Fin n := ⟨n - (t + 1),by omega⟩
    have hi : i.val = n - (t + 1) := rfl
    by_cases hbi : b.val i i = e.val i i
    · apply ih b hb hk
      intro l hl
      rcases lt_or_eq_of_le (show l ≤ i by omega) with h | h
      · exact hprev _ (by omega)
      rwa [h]
    have hn := diag_ne hb he i (fun j hj => hprev _ (by omega)) hbi
    have hj' : i.val + 1 < n := by
      by_contra ht
      exact hn ((front_last b i (by intro l; omega)).trans (front_last e i
        (by intro l; omega)).symm)
    let j : Fin n := ⟨i.val+1,hj'⟩
    have hij : i < j := by change i.val < i.val+1; omega
    have hfree : FreeAt f hij := by
      by_contra hn'
      exact hn (hk i ⟨j,hij,rfl,hn'⟩)
    let u := Units.mk0 (e.val i i / b.val i i) (div_ne_zero (he i).1 (hb i).1)
    let m := b * tor hij u
    have hm : Mono m 1 := by simpa using mono_mul hb (mono_tor hij u)
    have heq : f (a*m) = f (a*b) := by unfold m; rw [← mul_assoc]; exact hfree.1 _ _
    rw [← heq]
    apply ih m hm
    · intro l hl
      exact (front_tor b hij rfl u (by rintro rfl; exact not_rigid hij rfl hfree hl)).trans
        (hk _ hl)
    intro l hl
    unfold m
    rw [mono_right (mono_tor hij u), Equiv.Perm.one_apply, tor, diag2n_coe,
      Matrix.diagonal_apply_eq]
    by_cases hli : l = i
    · subst l; rw [ite_eq_left rfl]; exact mul_div_cancel₀ _ (show b.val i i ≠ 0 from (hb i).1)
    rw [ite_eq_right hli, ite_eq_right (show l ≠ j by omega), mul_one]
    exact hprev l (by omega)

omit [Finite F] in
private lemma front_tor_here (g : SL(n, F)) (h : i < j) (t : Fˣ) :
    front i (g * tor h t).val = front i g.val * t.val := by
  change front i (g.val * (tor h t).val) = _
  have hm : Mono (tor h t) 1 := mono_tor h t
  have hd (a b : Fin n) (ha : i < a) (hb : b ≤ i) : (tor h t).val a b = 0 :=
    (hm b).2.1 a (ne_of_gt (hb.trans_lt ha))
  rw [front_mul (k := i) hd, front_diag hm]
  congr 1
  let u : Set.Iic i := ⟨i,Set.mem_Iic.mpr le_rfl⟩
  rw [Finset.prod_eq_single_of_mem u (Finset.mem_univ u)]
  · simp [u,tor,diag2n_coe]
  intro l _ hl
  have hli : l.val ≠ i := fun h => hl (Subtype.ext h)
  have hlj := (lt_of_le_of_lt (show l.val ≤ i from l.2) h).ne
  simp [tor,diag2n_coe,hli,hlj]

private lemma front_mono {a : SL(n, F)} {τ : Equiv.Perm (Fin n)} (ha : Mono a τ)
    (ht : StrictAnti τ) (hbi : Bi f) (g : SL(n, F)) :
    ∃ b : SL(n, F), ∃ σ : Equiv.Perm (Fin n), Mono b σ ∧ f (a * b) = f (a * g) ∧
      ∀ k, front k b.val = front k g.val := by
  obtain ⟨l,r,σ,hm⟩ := monomial (a*g)
  let c := a⁻¹ * l.val * a
  have hlow : Upper c.val.transpose := by
    have hanti : StrictAnti (τ⁻¹ : Equiv.Perm (Fin n)) := by
      intro i j h
      apply ht.lt_iff_gt.mp
      simpa using h
    intro i j hji
    obtain ⟨i, rfl⟩ := τ.symm.surjective i
    obtain ⟨j, rfl⟩ := τ.symm.surjective j
    have hij := hanti.le_iff_ge.mp hji
    have he := mono_right (mono_inv ha) c (τ⁻¹ j) i
    rw [show c * a⁻¹ = a⁻¹ * l.val from mul_inv_cancel_right _ _, mono_left (mono_inv ha),
      l.2 j i hij] at he
    change c.val (τ⁻¹ j) (τ⁻¹ i) = if τ⁻¹ i = τ⁻¹ j then 1 else 0
    apply mul_right_cancel₀ ((mono_inv ha i).1)
    rw [← he]
    by_cases h : i = j
    · subst j; simp
    simp [h, Ne.symm h]
  refine ⟨c*g*r.val,τ⁻¹*σ,?_,?_,?_⟩
  · have h := mono_mul (mono_inv ha) hm
    rw [show a⁻¹ * (l.val * (a*g) * r.val) = c*g*r.val from by unfold c; group] at h
    exact h
  · rw [show a * (c*g*r.val) = l.val*(a*g)*r.val from by unfold c; group, hbi]
  intro k
  change front k ((c.val * g.val) * r.val.val) = _
  rw [front_upper _ _ r.2,front_lower _ _ hlow]

private lemma to_diagonal (hf : Rule f) (hbi : Bi f) {a : SL(n, F)} {τ : Equiv.Perm (Fin n)}
    (ha : Mono a τ) (ht : StrictAnti τ) (g : SL(n, F))
    (hgood : f (a * g) ≠ 0 ∨ ∀ i, Rigid f i → front i g.val ≠ 0) :
    ∃ d : SL(n, F), Mono d 1 ∧ f (a * d) = f (a * g) ∧ ∀ i, Rigid f i →
      front i d.val = front i g.val := by
  obtain ⟨b,σ,hm,he,hc⟩ := front_mono ha ht hbi g
  obtain ⟨d,hd,hv,hk⟩ := sort_mono hf ha ht hm (by simpa only [he,hc] using hgood)
  exact ⟨d,hd,hv.trans he,fun i hi => (hk i hi).trans (hc i)⟩

omit [Finite F] in
/-- Right multiplication by a special linear matrix realizes any nonzero scale factors on the rigid
cuts. -/
lemma scale_front (f : SL(n, F) → ZMod p) (c : {i // Rigid f i} → Fˣ) :
    ∃ d : SL(n, F), ∀ (g : SL(n, F)) (i : {i // Rigid f i}),
      front i.val (g * d).val = front i.val g.val * (c i).val := by
  classical
  let T := {i // Rigid f i}
  suffices ∀ s : Finset T, ∃ d : SL(n, F), ∀ (g : SL(n, F)) (i : T),
      front i.val (g*d).val = front i.val g.val * (if i ∈ s then (c i).val else 1) by
    simpa only [Finset.mem_univ, ite_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert i s h ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨j,hij,had,_⟩ := i.2
    refine ⟨d * tor hij (c i),?_⟩
    intro g l
    rw [← mul_assoc]
    by_cases hl : l = i
    · subst l; rw [front_tor_here _ hij, hd]; simp [h]
    rw [front_tor _ hij had _ (fun h => hl (Subtype.ext h)),hd]; simp [hl]

/-- Over a finite field, if `f` is bi-invariant and satisfies `Rule` and `a` is a reversing monomial
matrix, `f (a * g)` depends only on the rigid leading minors of `g`. -/
theorem factor_minor (hf : Rule f) (hbi : Bi f) {a : SL(n, F)} {τ : Equiv.Perm (Fin n)}
    (ha : Mono a τ) (ht : StrictAnti τ) :
    ∃ ψ : ({i // Rigid f i} → F) → ZMod p,
      (∀ g : SL(n, F), f (a * g) = ψ (fun i => front i.val g.val)) ∧
      ∀ z, (∃ i, z i = 0) → ψ z = 0 := by
  classical
  let T := {i // Rigid f i}
  let b (g : SL(n, F)) (i : T) := front i.val g.val
  let E (z : T → F) := ∃ g, b g = z ∧ f (a*g) ≠ 0
  have good {g} (h : f (a*g) ≠ 0) (i : T) : b g i ≠ 0 := by
    obtain ⟨d,hd,_,hk⟩ := to_diagonal hf hbi ha ht g (.inl h)
    unfold b
    rw [← hk _ i.2, front_diag hd]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (hd j.val).1
  refine ⟨fun z => if h : E z then f (a*h.choose) else 0,?_,?_⟩
  · intro g
    change f (a*g) = if h : E (b g) then _ else _
    split_ifs with h
    · have hk := h.choose_spec.1
      have hv := h.choose_spec.2
      have hz : ∀ i, Rigid f i → front i g.val ≠ 0 := by
        intro i hi
        change b g ⟨i,hi⟩ ≠ 0
        rw [← hk]; apply good hv
      obtain ⟨d,hd,he,h₁⟩ := to_diagonal hf hbi ha ht g (.inr hz)
      obtain ⟨e,he',heq,h₂⟩ := to_diagonal hf hbi ha ht h.choose (.inl hv)
      rw [← he,← heq]
      apply diag_value hd he'
      intro i hi
      rw [h₁ i hi, h₂ i hi]
      exact congrFun hk.symm ⟨i,hi⟩
    by_contra hne; exact h ⟨g,rfl,hne⟩
  rintro z ⟨i,hi⟩
  change (if h : E z then f (a*h.choose) else 0) = 0
  split_ifs with h
  · exact (good h.choose_spec.2 i ((congrFun h.choose_spec.1 _).trans hi)).elim
  rfl

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Flags
