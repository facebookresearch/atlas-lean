/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FifteenA1SelmerBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilRank
import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil
import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Tactic

/-!
# Rank zero on the rational model of the modular curve of level fifteen

Main's `ModularCurve.FifteenA1.selmerBound` bounds the pair of square classes. To pass from
this bound to rank, translate by rational torsion and halve the result on the split cubic.
The torsion - free quotient is then a finitely generated free group on which doubling is onto.
-/

namespace MathlibExt.NumberTheory
open WeierstrassCurve Affine ModularCurve.FifteenA1 Polynomial
noncomputable section
private abbrev W := shortW
private instance xzfmwrInst1 : W.IsElliptic := by
  rw [isElliptic_iff]; apply isUnit_iff_ne_zero.mpr; norm_num [W, shortW, Δ,b₂,b₄,b₆,b₈]
private lemma cubic (x y : ℚ) : W.Equation x y ↔ y ^ 2 = (x - 12) * (x + 4) * (x + 13) := by
  rw [equation_iff]; simp only [shortW_a₁, zero_mul, add_zero, shortW_a₃, shortW_a₂,
    shortW_a₄, neg_mul, shortW_a₆]
  constructor <;> intro h <;> linear_combination h
private abbrev G := W.Point
private abbrev Tors := Submodule.torsion ℤ G
private abbrev FreeQ := G ⧸ Tors
private abbrev π := (Tors).mkQ
private lemma killed {P : G} {n : ℕ} (hn : n ≠ 0) (H : n • P = 0) : π P = 0 := by
  rw [show π P = 0 ↔ P∈Tors from Submodule.Quotient.mk_eq_zero Tors]; refine ⟨⟨(n:ℤ),?_⟩,?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hn)
  · simpa using H
private lemma orderTwo (x : ℚ) (h : W.Nonsingular x 0) : π (.some _ _ h) = 0 := by
  apply killed (n := 2) (by decide); rw [two_smul]
  exact Point.add_of_Y_eq rfl (by simp [negY,shortW])
private lemma half {x y : ℚ} (h : W.Nonsingular x y) {a b c : ℚ}
    (ha : a ^ 2 = x - 12) (hb : b ^ 2 = x + 4) (hc : c ^ 2 = x + 13) (hp : a * b * c = y) :
    ∃ H : G, H + H = .some _ _ h := by
  let t := a * b + a * c + b * c; let u := x + t; let d := a + b + c
  let Y := (a + b) * (a + c) * (b + c)
  have A : u - 12 = (a + b) * (a + c) := by dsimp [u,t]; linear_combination -ha
  have B : u + 4 = (a + b) * (b + c) := by dsimp [u,t]; linear_combination -hb
  have C : u + 13 = (a + c) * (b + c) := by dsimp [u,t]; linear_combination -hc
  have yz : Y ≠ 0 := by
    dsimp [Y]; refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    all_goals intro e; first | have e' := eq_neg_of_add_eq_zero_left e; rw [e'] at ha; nlinarith
                             | have e' := eq_neg_of_add_eq_zero_left e; rw [e'] at hb; nlinarith
  have eq : W.Equation u Y := (cubic _ _).mpr (by rw [A,B,C]; dsimp [Y]; ring)
  let H := W.equation_iff_nonsingular.mp eq
  have ne : Y ≠ W.negY u Y := by
    simp only [negY, shortW_a₁, zero_mul, sub_zero, shortW_a₃, ne_eq]
    exact fun e ↦ yz (by linarith)
  have slope : W.slope u u Y Y = d := by
    rw [slope_of_Y_ne rfl ne]; apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
    change 3 * u ^ 2 + 2 * 5 * u + (-152) - 0 * Y = d * (Y - W.negY u Y)
    simp only [negY,shortW_a₁,shortW_a₃,zero_mul,sub_neg_eq_add,sub_zero]
    calc
      _ = (u - 12) * (u + 4) + (u - 12) * (u + 13) + (u + 4) * (u + 13) := by ring
      _ = _ := by rw [A,B,C]; dsimp [d,Y]; ring
  have X : W.addX u u d = x := by dsimp [addX,d,u,t,shortW]; linear_combination ha + hb + hc
  refine ⟨Point.some _ _ H,?_⟩
  rw [Point.add_some (fun e ↦ ne e.2),Point.some.injEq,slope]; refine ⟨X,?_⟩
  simp only [addY,negAddY,negY,X,shortW_a₁,shortW_a₃]; dsimp [Y,d,u,t]; linear_combination hp
private lemma halfOfSquares {x y : ℚ} (h : W.Nonsingular x y) {a b : ℚ}
    (ha : a ^ 2 = x - 12) (hb : b ^ 2 = x + 4) : ∃ R : FreeQ, 2 • R = π (.some _ _ h) := by
  by_cases hy : y = 0
  · subst y; exact ⟨0,by rw [smul_zero,orderTwo]⟩
  have c := (cubic x y).mp h.1
  have nz : a * b ≠ 0 := by
    intro z; rw [← ha,← hb,← mul_pow,z] at c; exact hy (by nlinarith)
  let r := y / (a * b)
  have hr : r ^ 2 = x + 13 := by
    dsimp [r]; rw [div_pow,div_eq_iff (pow_ne_zero _ nz),mul_pow,ha,hb]
    linear_combination c
  obtain ⟨Q,hQ⟩ := half h ha hb hr (by dsimp [r]; rw [mul_comm,div_mul_cancel₀ _ nz])
  exact ⟨π Q,by rw [two_smul,← map_add,hQ]⟩
private lemma chord {x y u v : ℚ} (h : W.Nonsingular x y) (k : W.Nonsingular u v)
    (ne : ¬ (x = u ∧ y = W.negY u v)) (e : ℚ) (he : (e - 12) * (e + 4) * (e + 13) = 0) :
    ∃ a : ℚ, (x - e) * (u - e) * (W.addX x u (W.slope x u y v) - e) = a ^ 2 := by
  let m := W.slope x u y v
  have fact := congrArg (Polynomial.eval e) (W.addPolynomial_slope h.1 k.1 ne)
  simp only [eval_neg,eval_mul,eval_sub,eval_X,eval_C] at fact
  refine ⟨m * (e - x) + y,?_⟩
  have eq : (W.addPolynomial x y m).eval e =
      (m * (e - x) + y) ^ 2 - (e - 12) * (e + 4) * (e + 13) := by
    simp [addPolynomial,linePolynomial,shortW,WeierstrassCurve.Affine.polynomial]; ring
  rw [he,sub_zero] at eq; linear_combination -fact + eq
private lemma shift {x y u v D E : ℚ} (h : W.Nonsingular x y) (k : W.Nonsingular u v)
    (kd : π (.some _ _ k) = 0) (D0 : D ≠ 0) (E0 : E ≠ 0)
    (xp : IsSqClass D (x - 12)) (xq : IsSqClass E (x + 4))
    (up : IsSqClass D (u - 12)) (uq : IsSqClass E (u + 4)) :
    ∃ R : FreeQ, 2 • R = π (.some _ _ h) := by
  let P : G := .some _ _ h; let T : G := .some _ _ k
  suffices hh : ∃ R : FreeQ, 2 • R = π (P + T) by simpa [P,T,map_add,kd] using hh
  by_cases ne : x = u ∧ y = W.negY u v
  · exact ⟨0,by change 2 • (0 : FreeQ) = π (.some _ _ h + .some _ _ k)
                rw [Point.add_of_Y_eq ne.1 ne.2,map_zero,smul_zero]⟩
  change ∃ R : FreeQ, 2 • R = π (.some _ _ h + .some _ _ k)
  rw [Point.add_some ne]
  have sqr {d r t X : ℚ} (d0 : d ≠ 0) (hr : IsSqClass d r) (ht : IsSqClass d t)
      (H : ∃ a : ℚ, r * t * X = a ^ 2) : ∃ w : ℚ, w ^ 2 = X := by
    obtain ⟨i,hi,rfl⟩ := hr; obtain ⟨j,hj,rfl⟩ := ht; obtain ⟨w,hw⟩ := H
    exact ⟨w / (d * i * j),by field_simp; linear_combination -hw⟩
  obtain ⟨i,hi⟩ := sqr D0 xp up (chord h k ne 12 (by norm_num))
  obtain ⟨j,hj⟩ := sqr E0 xq uq (by
    simpa only [sub_neg_eq_add] using chord h k ne (-4) (by norm_num))
  exact halfOfSquares _ hi hj

private lemma twiceOnto : Function.Surjective (fun R : FreeQ ↦ 2 • R) := by
  intro r; induction r using Submodule.Quotient.induction_on with | _ P => ?_
  change ∃ R : FreeQ, 2 • R = π P
  cases P with
  | zero => exact ⟨0,by rw [← Point.zero_def,map_zero,smul_zero]⟩
  | some x y h =>
    by_cases hy : y = 0
    · subst y; exact ⟨0,by rw [smul_zero]; exact (orderTwo _ _).symm⟩
    have he := (cubic x y).mp h.1
    have h12 : x ≠ 12 := by intro c; rw [c] at he; apply hy; nlinarith
    have hm4 : x≠ -4 := by intro c; rw [c] at he; apply hy; nlinarith
    obtain ⟨w,hw,h1,h2⟩ := selmerBound (Point.some _ _ h)
    rw [deltaPair_some] at h1 h2; simp only [ite_eq_right h12,ite_eq_right hm4] at h1 h2
    simp only [V₀,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · obtain ⟨a,_,ha⟩ := h1; obtain ⟨b,_,hb⟩ := h2
      exact halfOfSquares h (a := a) (b := b) (by simpa using ha.symm) (by simpa using hb.symm)
    · let k : W.Nonsingular (-8) 20 := W.equation_iff_nonsingular.mp ((cubic _ _).mpr (by norm_num))
      apply shift h k _ (by decide) (by decide) h1 h2
        ⟨2,by decide,by norm_num⟩ ⟨2,by decide,by norm_num⟩
      apply killed (n := 4) (by decide); rw [show (4:ℕ) = 2 * 2 by decide,mul_smul]
      rw [two_smul ℕ (Point.some _ _ k),Point.add_some (by norm_num [negY,shortW]),two_smul]
      apply Point.add_of_Y_eq rfl
      norm_num [WeierstrassCurve.Affine.slope,addY,negAddY,addX,negY,shortW]
    · let k : W.Nonsingular (-13) 0 := W.equation_iff_nonsingular.mp ((cubic _ _).mpr (by norm_num))
      exact shift h k (orderTwo _ _) (by decide) (by decide) h1 h2
        ⟨5,by decide,by norm_num⟩ ⟨3,by decide,by norm_num⟩
    · let k : W.Nonsingular 32 180 := W.equation_iff_nonsingular.mp ((cubic _ _).mpr (by norm_num))
      apply shift h k _ (by decide) (by decide) h1 h2
        ⟨2,by decide,by norm_num⟩ ⟨6,by decide,by norm_num⟩
      apply killed (n := 4) (by decide); rw [show (4:ℕ) = 2 * 2 by decide,mul_smul]
      rw [two_smul ℕ (Point.some _ _ k),Point.add_some (by norm_num [negY,shortW]),two_smul]
      apply Point.add_of_Y_eq rfl
      norm_num [WeierstrassCurve.Affine.slope,addY,negAddY,addX,negY,shortW]

/-- **The curve $y^2+xy+y=x^3+x^2-10x-10$, a model of $X_0(15)$, has Mordell–Weil rank zero.**
The existing Selmer bound gives four possible pairs of square classes; the halving and
translation argument makes the torsion-free quotient divisible by two. Finite generation,
not an assumption that the known eight points exhaust the group, finishes the proof.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 26, proof of
Theorem 26.6, p. 7, <https://math.mit.edu/classes/18.783/2019/LectureNotes26.pdf>.
The notes report the rank on this model. The descent uses the $2$-Selmer bound for this curve. -/
public theorem xzero_fifteen_has_mordell_weil_rank_zero :
    let E : WeierstrassCurve ℚ := ⟨1,1,1,-10,-10⟩
    ∃ h : E.IsElliptic, @WeierstrassCurve.mordellWeilRank ℚ _ _ E h = 0 := by
  intro E; let eE : E.IsElliptic := (isElliptic_iff _).mpr (by norm_num [E,Δ,b₂,b₄,b₆,b₈])
  let C : VariableChange ℚ := ⟨Units.mk0 2 (by decide),0,1,4⟩
  have hC : C • W = E := by ext <;> norm_num [C,E,W,shortW,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆]
  let equiv : E.toAffine.Point ≃+ G := hC ▸ Point.variableChangeAddEquiv C W
  let fg := MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil W
  let fgG : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_of_surjective
      (f := (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).toAddMonoidHom)
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).surjective)
  have htop : (nsmulAddMonoidHom (α := FreeQ) 2).range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr twiceOnto
  have card := AddSubgroup.index_range_nsmul FreeQ 2
  rw [htop,AddSubgroup.index_top] at card
  have rk : Module.finrank ℤ FreeQ = 0 := by
    by_contra n; have := Nat.one_lt_pow n (show 1 < 2 by decide); omega
  refine ⟨eE,?_⟩; rw [WeierstrassCurve.mordellWeilRank_eq_rank_int,equiv.toIntLinearEquiv.rank_eq,
    ← rank_quotient_eq_of_le_torsion (R := ℤ) (M := G) (le_refl Tors),
    ← Module.finrank_eq_rank,rk,Nat.cast_zero]

end
end MathlibExt.NumberTheory
