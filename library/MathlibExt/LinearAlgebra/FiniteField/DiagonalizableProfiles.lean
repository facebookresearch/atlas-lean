/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp

/-!
# Diagonalizable matrices by eigenspace dimension

A frame adapted to the labelled eigenspaces determines a diagonalizable operator. Conversely,
once the operator is fixed, one may choose a frame in each eigenspace independently. This gives
a division-free count for each dimension profile, including zero-dimensional eigenspaces.
-/

namespace Matrix.DiagonalizableProfile

open Module LinearMap

private abbrev Space (K : Type*) (n : ℕ) := Fin n → K
private noncomputable abbrev glOrder (K : Type*) [Field K] (n : ℕ) :=
  Nat.card (Matrix.GeneralLinearGroup (Fin n) K)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev Spans (f : End K V) := (⨆ a : K, f.eigenspace a) = ⊤
private abbrev Fiber (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : K → ℕ) :=
  {f : End K V // Spans f ∧ ∀ a, finrank K (f.eigenspace a) = m a}
private abbrev Blocks (m : K → ℕ) := ∀ a, Space K (m a)

section
variable [Finite K]

open Classical in
private noncomputable def assemble (f : End K V) (hf : Spans f) {m : K → ℕ}
    (b : ∀ a, Space K (m a) ≃ₗ[K] f.eigenspace a) : Blocks m ≃ₗ[K] V := by
  let _ := Fintype.ofFinite K
  let s := DirectSum.linearEquivFunOnFintype K K (fun a => ↥(f.eigenspace a))
  exact (LinearEquiv.piCongrRight b).trans (s.symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap f.eigenspace)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep hf)))

open Classical in
private theorem assemble_single (f : End K V) (hf : Spans f) {m : K → ℕ}
    (b : ∀ a, Space K (m a) ≃ₗ[K] f.eigenspace a) (a : K) (x : Space K (m a)) :
    assemble f hf b (Pi.single a x) = (b a x : V) := by
  have h : LinearEquiv.piCongrRight b (Pi.single a x) = Pi.single a (b a x) := by
    ext j; by_cases hj : j = a
    · subst j; simp
    · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne hj]
  simp only [assemble, LinearEquiv.trans_apply, h, DirectSum.linearEquivFunOnFintype_symm_single]
  exact DirectSum.coeLinearMap_lof f.eigenspace a (b a x)

open Classical in
private theorem frame_ext {m : K → ℕ} {e e' : Blocks m ≃ₗ[K] V}
    (h : ∀ a x, e (Pi.single a x) = e' (Pi.single a x)) : e = e' := by
  let _ := Fintype.ofFinite K
  exact LinearEquiv.toLinearMap_injective (LinearMap.pi_ext h)

private def diag (m : K → ℕ) : End K (Blocks m) where
  toFun x a := a • x a
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

private noncomputable abbrev op {m : K → ℕ} (e : Blocks m ≃ₗ[K] V) := e.conj (diag m)

omit [Finite K] in
open Classical in
private lemma axis_mem {m : K → ℕ} (e : Blocks m ≃ₗ[K] V) (a : K) (x : Space K (m a)) :
    e (Pi.single a x) ∈ (op e).eigenspace a := by
  rw [Module.End.mem_eigenspace_iff, ← map_smul, op, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]; apply congrArg e
  ext j; by_cases hj : j = a
  · subst j; simp [diag]
  · simp [diag, Pi.single_eq_of_ne hj]

open Classical in
private noncomputable def axisEquiv {m : K → ℕ} (e : Blocks m ≃ₗ[K] V) (a : K) :
    Space K (m a) ≃ₗ[K] (op e).eigenspace a := by
  let t := (e.toLinearMap ∘ₗ LinearMap.single K (fun j => Space K (m j)) a).codRestrict
    ((op e).eigenspace a) (axis_mem e a)
  refine LinearEquiv.ofBijective t ⟨?_, ?_⟩
  · intro x y h; have h' := e.injective (congrArg Subtype.val h)
    simpa using congrFun h' a
  · intro y; let z := e.symm y.val
    have h := Module.End.mem_eigenspace_iff.mp y.prop
    have hz : diag m z = a • z := by
      apply e.injective; change op e y.val = e (a • e.symm y.val)
      simpa using h
    have off (j : K) (hj : j ≠ a) : z j = 0 := by
      have he : j • z j = a • z j := congrFun hz j
      exact (smul_eq_zero.mp (show (j - a) • z j = 0 by rw [sub_smul, he, sub_self])).resolve_left
        (sub_ne_zero.mpr hj)
    refine ⟨z a, Subtype.ext ?_⟩
    change e (Pi.single a (z a)) = y.val
    rw [← e.apply_symm_apply y.val]; apply congrArg e; change Pi.single a (z a) = z
    ext j; by_cases hj : j = a
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj, off j hj]

open Classical in
private theorem op_spans {m : K → ℕ} (e : Blocks m ≃ₗ[K] V) : Spans (op e) := by
  apply top_unique; intro y _; obtain ⟨z, rfl⟩ := e.surjective y
  let _ := Fintype.ofFinite K
  have h : ∑ a, Pi.single a (z a) = z := LinearMap.sum_single_apply _ _
  rw [← h, map_sum]; exact Submodule.sum_mem _ fun a _ =>
    Submodule.mem_iSup_of_mem a (axis_mem e a (z a))

private abbrev Framed (m : K → ℕ) (V : Type*) [AddCommGroup V] [Module K V] :=
  Σ f : Fiber K V m, ∀ a, Space K (m a) ≃ₗ[K] f.val.eigenspace a

private noncomputable def flatten {m : K → ℕ} (d : Framed m V) : Blocks m ≃ₗ[K] V :=
  assemble d.1.val d.1.prop.1 d.2

open Classical in
private theorem frame_spec {m : K → ℕ} (d : Framed m V) : op (flatten d) = d.1.val := by
  let e := flatten d
  suffices h : (op e) ∘ₗ e.toLinearMap = d.1.val ∘ₗ e.toLinearMap by
    ext y; obtain ⟨z, rfl⟩ := e.surjective y; exact LinearMap.congr_fun h z
  let _ := Fintype.ofFinite K
  apply LinearMap.pi_ext; intro a x
  have h := Module.End.mem_eigenspace_iff.mp (axis_mem e a x)
  have h' : e (Pi.single a x) = (d.2 a x : V) := assemble_single ..
  change op e (e (Pi.single a x)) = d.1.val (e (Pi.single a x))
  rw [h, h']; exact (Module.End.mem_eigenspace_iff.mp (d.2 a x).prop).symm

open Classical in
private theorem flatten_bijective {m : K → ℕ} :
    Function.Bijective (flatten (K := K) (m := m) (V := V)) := by
  constructor
  · rintro ⟨f, b⟩ ⟨g, c⟩ he
    have eq : f = g := Subtype.ext ((frame_spec ⟨f, b⟩).symm.trans
      ((congrArg op he).trans (frame_spec ⟨g, c⟩)))
    subst g; congr 1; funext a; apply LinearEquiv.ext; intro x; apply Subtype.ext
    change (b a x : V) = (c a x : V)
    rw [← assemble_single f.val f.prop.1 b a x, ← assemble_single f.val f.prop.1 c a x]
    exact DFunLike.congr_fun he _
  · intro e
    let f : Fiber K V m := ⟨op e, op_spans e, fun a =>
      (axisEquiv e a).finrank_eq.symm.trans (by simp [Space])⟩
    exact ⟨⟨f, axisEquiv e⟩, frame_ext (fun a x => assemble_single _ _ (axisEquiv e) a x)⟩

end

variable [Fintype K]

private theorem block_dim (m : K → ℕ) : finrank K (Blocks m) = ∑ a, m a := by
  rw [Module.finrank_pi_fintype]; simp [Space]

private noncomputable def glEquiv (K : Type*) [Field K] (n : ℕ) :=
  (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Space K n))

private theorem fixed_card (m : K → ℕ) {n : ℕ} (hn : ∑ a, m a = n) :
    Nat.card (Fiber K (Space K n) m) * ∏ a, glOrder K (m a) = glOrder K n := by
  classical
  let V := Space K n
  let basis (f : Fiber K V m) (a : K) : Space K (m a) ≃ₗ[K] f.val.eigenspace a :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Space, f.prop.2 a])
  let h (f : Fiber K V m) (a : K) : Matrix.GeneralLinearGroup (Fin (m a)) K ≃
      (Space K (m a) ≃ₗ[K] f.val.eigenspace a) :=
    (glEquiv K (m a)).toEquiv.trans {
      toFun g := g.trans (basis f a)
      invFun e := e.trans (basis f a).symm
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  let d := (Equiv.sigmaEquivProd (Fiber K V m) (∀ a, Matrix.GeneralLinearGroup (Fin (m a)) K)).symm
  let z : Blocks m ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _
    (by rw [block_dim, hn]; simp [V, Space])
  let torsor : (Blocks m ≃ₗ[K] V) ≃ (V ≃ₗ[K] V) := {
    toFun e := z.symm.trans e
    invFun g := z.trans g
    left_inv _ := by ext; simp
    right_inv _ := by ext; simp }
  let b := Equiv.sigmaCongrRight fun f => Equiv.piCongrRight (h f)
  let e := Equiv.ofBijective (flatten (m := m) (V := V)) flatten_bijective
  have w := Nat.card_congr (((d.trans b).trans e).trans (torsor.trans (glEquiv K n).toEquiv.symm))
  simpa only [Nat.card_prod, Nat.card_pi] using w

private theorem sum_dims {n : ℕ} (f : End K (Space K n)) (hf : Spans f) :
    ∑ a : K, finrank K (f.eigenspace a) = n := by
  let m (a : K) := finrank K (f.eigenspace a)
  let b (a : K) : Space K (m a) ≃ₗ[K] f.eigenspace a :=
    LinearEquiv.ofFinrankEq _ _ (by simp [m, Space])
  exact (block_dim m).symm.trans ((assemble f hf b).finrank_eq.trans (by simp [Space]))

private abbrev Profiles (K : Type*) [Fintype K] (n : ℕ) :=
  {m : K → Fin (n + 1) // ∑ a, (m a : ℕ) = n}

private noncomputable def prof {n : ℕ} (f : End K (Space K n)) (hf : Spans f) : Profiles K n :=
  ⟨fun a => ⟨finrank K (f.eigenspace a), Nat.lt_succ_of_le (by
    simpa [Space] using (f.eigenspace a).finrank_le)⟩, sum_dims f hf⟩

private noncomputable def splitProfile (n : ℕ) : {f : End K (Space K n) // Spans f} ≃
    Σ m : Profiles K n, Fiber K (Space K n) (fun a => (m.val a : ℕ)) where
  toFun f := ⟨prof f.val f.prop, f.val, f.prop, fun _ => rfl⟩
  invFun d := ⟨d.2.val, d.2.prop.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m, hm⟩, ⟨f, hf, hg⟩⟩
    have he : (prof f hf).val = m := funext fun a => Fin.ext (hg a)
    subst m; rfl

private theorem total [DecidableEq K] (n : ℕ) :
    (Nat.card {f : End K (Space K n) // Spans f} : ℚ) = ∑ m : Profiles K n,
      (glOrder K n : ℚ) / ∏ a, (glOrder K (m.val a) : ℚ) := by
  classical
  have : Finite (End K (Space K n)) := Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.card_congr (splitProfile (K := K) n), Nat.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro m _
  have h := fixed_card (K := K) (fun a => (m.val a : ℕ)) m.prop
  have hp (k : ℕ) : 0 < glOrder K k := Nat.card_pos
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun a _ => by exact_mod_cast (hp _).ne'))).mpr
  exact_mod_cast h

end Matrix.DiagonalizableProfile

namespace Matrix

open Module DiagonalizableProfile

/-- **Count of diagonalizable matrices with prescribed eigenspace dimensions.** Let $K$ be a
finite field. For a function $m:K\to\mathbb N$ with $\sum_{a\in K}m(a)=n$, let $D(m)$ count
$n\times n$ matrices over $K$ whose eigenspaces span and whose $a$-eigenspace has dimension $m(a)$
for each $a\in K$. Write $G_j=|\mathrm{GL}_j(K)|$. Then

$$D(m)\prod_{a\in K}G_{m(a)}=G_n.$$

Source: K. E. Morrison, *Integer Sequences and Matrices Over Finite Fields*, Journal of Integer
Sequences 9 (2006), Article 06.2.1,
Theorem 2.3 and proof,
[pp. 20–21](https://cs.uwaterloo.ca/journals/JIS/VOL9/Morrison/morrison37.pdf#page=20).
The proof identifies the centralizer factors for each eigenspace. The division-free count for
one labelled dimension profile is derived here. -/
public theorem natCard_diagonalizable_eigenspace_profile (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (m : K → ℕ) (hm : ∑ a, m a = n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // (⨆ a : K, End.eigenspace A.toLin' a) = ⊤ ∧
      ∀ a, finrank K (End.eigenspace A.toLin' a) = m a} *
        ∏ a, Nat.card (Matrix.GeneralLinearGroup (Fin (m a)) K) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) K) := by
  let e := Matrix.toLin'.toEquiv.subtypeEquiv
    (p := fun A : Matrix (Fin n) (Fin n) K => Spans A.toLin' ∧
      ∀ a, finrank K (End.eigenspace A.toLin' a) = m a)
    (q := fun f => Spans f ∧ ∀ a, finrank K (End.eigenspace f a) = m a) (fun _ => Iff.rfl)
  rw [Nat.card_congr e]; exact fixed_card m hm

/-- **Number of diagonalizable matrices over a finite field.** Let $G_j=|\mathrm{GL}_j(K)|$.
The number of $n\times n$ matrices diagonalizable over $K$ is the sum of
$G_n/\prod_{a\in K}G_{m(a)}$ over functions $m:K\to\mathbb N$ whose values sum to $n$. Each
value lies between zero and $n$, so the profiles are indexed by functions into $\{0,\ldots,n\}$.
The quotients are in $\mathbb Q$, and eigenvalues are labelled by the elements of $K$.

Source: K. E. Morrison, *Integer Sequences and Matrices Over Finite Fields*, Journal of Integer
Sequences 9 (2006), Article 06.2.1,
[Theorem 2.3, pp. 20–21](https://cs.uwaterloo.ca/journals/JIS/VOL9/Morrison/morrison37.pdf#page=20).
The finite sum and its generating function are also stated in §1.9, p. 8. -/
public theorem natCard_diagonalizable_eq_sum_profiles (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (n : ℕ) :
    (Nat.card {A : Matrix (Fin n) (Fin n) K // (⨆ a : K, End.eigenspace A.toLin' a) = ⊤} : ℚ) =
      ∑ m : {m : K → Fin (n + 1) // ∑ a, (m a : ℕ) = n},
        (Nat.card (Matrix.GeneralLinearGroup (Fin n) K) : ℚ) /
          ∏ a, (Nat.card (Matrix.GeneralLinearGroup (Fin (m.val a)) K) : ℚ) := by
  let e := Matrix.toLin'.toEquiv.subtypeEquiv
    (p := fun A : Matrix (Fin n) (Fin n) K => Spans A.toLin')
    (q := Spans) (fun _ => Iff.rfl)
  rw [Nat.card_congr e]; exact total n

end Matrix
