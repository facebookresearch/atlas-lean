/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-!
# Boxes of exponent vectors

Boxes of integer exponent vectors, the choice of a subspace and of a dense part of a box on which
every nonzero linear quotient takes many values (`thin`), a bound on the fibers of a monomial map
(`fibers`), and the numerical parameters of the construction (`Params`).
-/

noncomputable section
namespace MatveevTwoLogsComplex.Internal.Grid
open Module Finset

-- A basis of coordinate projections on a subspace.
private theorem coordinates {α : Type} [Finite α] (W : Submodule ℂ (α → ℂ)) :
    ∃ (j : Fin (finrank ℂ W) → α) (E : W ≃ₗ[ℂ] (Fin (finrank ℂ W) → ℂ)),
      ∀ u i, E u i = u.val (j i) := by
  classical
  let c (i : α) : Module.Dual ℂ W := (LinearMap.proj i).comp W.subtype
  obtain ⟨s,hs,hsp,hli⟩ := exists_linearIndependent ℂ (Set.range c)
  let := (Set.finite_range c).subset hs |>.fintype
  let f : W →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun i => i.val
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hzero (a : Module.Dual ℂ W) (ha : a ∈ Submodule.span ℂ s) : a x = 0 := by
      induction ha using Submodule.span_induction with
      | mem a ha => exact congrFun hx (⟨a,ha⟩ : s)
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul _ _ _ h => simp [h]
    apply Subtype.ext; funext i
    apply hzero (c i)
    rw [hsp]; exact Submodule.subset_span (Set.mem_range_self i)
  have h₁ : Fintype.card s ≤ finrank ℂ W := by simpa using hli.fintype_card_le_finrank
  have h₂ : finrank ℂ W ≤ Fintype.card s := by
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  let e := (Fintype.equivFinOfCardEq (h₁.antisymm h₂)).symm
  choose j hj using (fun i : Fin (finrank ℂ W) => hs (e i).property)
  let E := LinearEquiv.ofInjectiveOfFinrankEq f hi (by simpa using h₂.antisymm h₁)
  refine ⟨j,E.trans (LinearEquiv.funCongrLeft ℂ ℂ e),?_⟩
  intro u i
  exact (DFunLike.congr_fun (hj i) u).symm

private lemma fiber_big {α β : Type} [DecidableEq β] {G : Finset α} (hg : G.Nonempty) (f : α → β) :
    ∃ H : Finset α, H ⊆ G ∧ H.Nonempty ∧ (∀ u ∈ H, ∀ v ∈ H, f u = f v) ∧
      G.card ≤ H.card * (G.image f).card := by
  classical
  let s := G.image f
  let h (b : β) := G.filter fun a => f a = b
  obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => (h b).card) (hg.image f)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  refine ⟨h (f u),filter_subset _ _,⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩,?_,?_⟩
  · intro a ha d hd; exact (mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm
  · exact card_le_mul_card_image G _ hmax

/-- The complex vector space `ℂⁿ`. -/
public abbrev V (n : ℕ) := Fin n → ℂ
variable {ι : Type} {S T J : ℕ} {u : ι → V 2} {x : ι → ℂ}

/-- The differences of `U` on `G` lie in `W`. -/
@[expose] public def along (G : Finset ι) {n : ℕ} (U : ι → V n) (W : Submodule ℂ (V n)) :=
  ∀ a ∈ G, ∀ b ∈ G, U a - U b ∈ W

open scoped Classical in
/-- Every linear map onto `ℂʳ`, `0 < r`, takes more than `T ^ r` values on `U` over `G`. -/
@[expose] public def spread (G : Finset ι) {n : ℕ} (U : ι → V n) (T : ℕ) :=
  ∀ {r : ℕ} (π : V n →ₗ[ℂ] V r), Function.Surjective π → 0 < r → T^r < (G.image (π ∘ U)).card

/-- A part of `G` along `W` on which `x` is constant has at most `T ^ dim W` points. -/
@[expose] public def small (G : Finset ι) (u : ι → V 2) (x : ι → ℂ) (T : ℕ) :=
  ∀ H ⊆ G, ∀ W : Submodule ℂ (V 2), along H u W →
    (∀ a ∈ H, ∀ b ∈ H, x a = x b) → H.card ≤ T^finrank ℂ W

/-- The coordinates `j i` of `u a`. -/
@[expose] public def pick {m : ℕ} (j : Fin m → Fin 2) (u : ι → V 2) (a : ι) : V m :=
  fun i => u a (j i)

/-- A subspace, a large part `H` of `G` along it, and coordinates in which `H` is spread. -/
public structure Frame (G : Finset ι) (u : ι → V 2) (T S J : ℕ) where
  /-- The subspace. -/
  W : Submodule ℂ (V 2)
  /-- The part of `G`. -/
  H : Finset ι
  sub : H ⊆ G
  alongW : along H u W
  /-- The selected coordinates. -/
  j : Fin (finrank ℂ W) → Fin 2
  /-- The coordinates on `W`. -/
  E : W ≃ₗ[ℂ] V (finrank ℂ W)
  coords : ∀ v i, E v i = v.val (j i)
  size : 4 * S * T^(finrank ℂ W + 1) < J * H.card
  wide : spread H (pick j u) T

private lemma drop {G : Finset ι} {W : Submodule ℂ (V 2)} (hw : along G u W)
    {m : ℕ} {j : Fin m → Fin 2} {E : W ≃ₗ[ℂ] V m} (hc : ∀ v i, E v i = v.val (j i))
    {r : ℕ} {π : V m →ₗ[ℂ] V r} (hp : Function.Surjective π)
    (he : ∀ a ∈ G, ∀ b ∈ G, π (pick j u a) = π (pick j u b)) :
    ∃ W' : Submodule ℂ (V 2), along G u W' ∧ finrank ℂ W' + r = finrank ℂ W := by
  let L := π.comp E.toLinearMap
  let W' := L.ker.map W.subtype
  refine ⟨W',?_,?_⟩
  · intro a ha b hb
    let v : W := ⟨_,hw a ha b hb⟩
    refine ⟨v,?_,rfl⟩
    have hv : E v = pick j u a - pick j u b := by
      funext i; rw [hc]; rfl
    change π (E v) = 0
    rw [hv,map_sub,he a ha b hb,sub_self]
  · have hr := L.finrank_range_add_finrank_ker
    have hsur : Function.Surjective L := hp.comp E.surjective
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top,finrank_pi,Fintype.card_fin] at hr
    have hin : Function.Injective (W.subtype.domRestrict L.ker) :=
      fun _ _ h => Subtype.ext (W.subtype_injective h)
    unfold W'
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hin,Nat.add_comm]
    exact hr

-- Iterated densest-fiber selection. A failure of any quotient inequality strictly
-- lowers the dimension and preserves the weighted cardinality inequality.
private theorem thin_aux {G : Finset ι} (n : ℕ)
    (W : Submodule ℂ (V 2)) (hn : finrank ℂ W = n)
    (H : Finset ι) (hsub : H ⊆ G) (hw : along H u W)
    (hsize : 4 * S * T ^ (n + 1) < J * H.card) : Nonempty (Frame G u T S J) := by
  classical
  induction n using Nat.strong_induction_on generalizing W H with
  | ind n ih =>
    subst n
    obtain ⟨j,E,hc⟩ := coordinates W
    by_cases h : spread H (pick j u) T
    · exact ⟨⟨W,H,hsub,hw,j,E,hc,hsize,h⟩⟩
    unfold spread at h
    push Not at h
    obtain ⟨r,π,hp,hr,hle⟩ := h
    have hH : H.Nonempty := by
      by_contra! h
      simp [h] at hsize
    obtain ⟨H',hs,_,he,hb⟩ := fiber_big hH (π ∘ pick j u)
    obtain ⟨W',hw',hd⟩ := drop (u := u) (G := H') (W := W)
      (fun a ha b hb => hw a (hs ha) b (hs hb)) (E := E) hc hp he
    refine ih (finrank ℂ W') (by omega) W' rfl H' (hs.trans hsub) hw' ?_
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (T^r))
    rw [mul_assoc (4*S), ← pow_add, show finrank ℂ W'+1+r = finrank ℂ W+1 by omega,
      mul_assoc J]
    exact hsize.trans_le (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hle)))

/-- A frame exists if `4 S T³ < J |G|`. -/
public theorem thin (G : Finset ι) (u : ι → V 2) (hs : 4 * S * T ^ 3 < J * G.card) :
    Nonempty (Frame G u T S J) :=
  thin_aux 2 ⊤ (by simp [V]) G (Subset.refl _) (fun _ _ _ _ => Submodule.mem_top) hs

open scoped Classical in
/-- If `small G u x T` and `π` is surjective, then
`4 S T ^ (r + 1) < J |{(π (pick F.j u a), x a) | a ∈ F.H}|`. -/
public theorem Frame.joint {G : Finset ι} (F : Frame G u T S J) (hs : small G u x T)
    {r : ℕ} (π : V (finrank ℂ F.W) →ₗ[ℂ] V r) (hp : Function.Surjective π) :
    4*S*T^(r+1) < J * (F.H.image (fun a => (π (pick F.j u a),x a))).card := by
  classical
  have hH : F.H.Nonempty := by
    by_contra! h
    have h' := F.size
    simp [h] at h'
  obtain ⟨H,hh,_,he,hb⟩ := fiber_big hH (fun a => (π (pick F.j u a),x a))
  obtain ⟨W,hw,hd⟩ := drop (u := u) (G := H) (W := F.W)
    (fun a ha b hb => F.alongW a (hh ha) b (hh hb)) (E := F.E) F.coords hp
    (fun a ha b hb => congrArg Prod.fst (he a ha b hb))
  have hcard := hs H (hh.trans F.sub) W hw (fun a ha b hb => congrArg Prod.snd (he a ha b hb))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (T^finrank ℂ W))
  rw [mul_assoc (4*S), ← pow_add, show r+1+finrank ℂ W = finrank ℂ F.W+1 by omega,
    mul_assoc J, mul_comm _ (T^finrank ℂ W)]
  exact F.size.trans_le (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ hcard)))

/-- Integer vectors with three coordinates. -/
public abbrev Z := Fin 3 → ℤ

/-- An integer vector as a complex vector. -/
@[expose] public def liftZ (a : Z) : V 3 := fun i => a i

-- A subspace of complex dimension d cuts out at most T^d elements of an
-- integer box of side cardinalities at most T.
private lemma box_card {G : Finset Z} (hc : ∀ i, (G.image fun a => a i).card ≤ T)
    (W : Submodule ℂ (V 3)) (hw : along G liftZ W) : G.card ≤ T ^ finrank ℂ W := by
  classical
  obtain ⟨j,E,he⟩ := coordinates W
  let β (i : Fin (finrank ℂ W)) := ↥(G.image (fun a => a (j i)))
  let f (a : G) : ∀ i, β i := fun i => ⟨a.val (j i),mem_image_of_mem _ a.property⟩
  have hi : Function.Injective f := by
    intro a b h
    let v : W := ⟨_,hw _ a.property _ b.property⟩
    have hv : E v = 0 := by
      funext i
      have eq : a.val (j i) = b.val (j i) := congrArg Subtype.val (congrFun h i)
      rw [he]
      change (a.val (j i) : ℂ) - b.val (j i) = 0
      rw [eq,sub_self]
    have hz : v = 0 := E.injective (by rw [hv,map_zero])
    have hz' : liftZ a.val - liftZ b.val = 0 := congrArg Subtype.val hz
    ext i
    exact_mod_cast (show (a.val i : ℂ) = b.val i from congrFun (sub_eq_zero.mp hz') i)
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_pi] at ht
  refine ht.trans ?_
  simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun i => Fintype.card (β i))
    (g := fun _ => T) (fun i _ => by simpa [β] using hc (j i)))

/-- The linear map `v ↦ (b p * v (p.succAbove j) - b (p.succAbove j) * v p)ⱼ`. -/
@[expose] public def minorMap (b : Z) (p : Fin 3) : V 3 →ₗ[ℂ] V 2 where
  toFun v j := (b p : ℂ) * v (p.succAbove j) - b (p.succAbove j) * v p
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

/-- The integer values of `minorMap b p` on integer vectors. -/
@[expose] public def μ (b : Z) (p : Fin 3) (a : Z) (j : Fin 2) : ℤ :=
  b p * a (p.succAbove j) - b (p.succAbove j) * a p

/-- `minorMap b p` on an integer vector is given by `μ b p`. -/
public lemma minor_eq (b a : Z) (p : Fin 3) (j : Fin 2) :
    minorMap b p (liftZ a) j = (μ b p a j : ℂ) := by simp [minorMap,liftZ,μ]

private lemma kernel {b : Z} {p : Fin 3} (hp : b p ≠ 0) {v : V 3} (h : minorMap b p v = 0) :
    v = (v p / b p) • liftZ b := by
  have hb : (b p : ℂ) ≠ 0 := by exact_mod_cast hp
  funext i
  change v i = v p / b p * b i
  by_cases he : i = p
  · rw [he,div_mul_cancel₀ _ hb]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
  have hh := congrFun h j
  simp [minorMap] at hh
  field_simp
  linear_combination hh

variable {K : Type*} [Field K] [NumberField K]
/-- The monomial `x ^ v 0 * y ^ v 1`. -/
@[expose] public def charK (x y : K) (v : Z) : K := x ^ v 0 * y ^ v 1

private def logDir (x y : K) (w : AbsoluteValue K ℝ) : V 3 →ₗ[ℂ] ℂ where
  toFun v := v 0 * (Real.log (w x) : ℂ) + v 1 * (Real.log (w y) : ℂ)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

omit [NumberField K] in
private lemma logDir_lift {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (w : AbsoluteValue K ℝ) (a : Z) :
    logDir x y w (liftZ a) = (Real.log (w (charK x y a)) : ℂ) := by
  have h₁ := (w.pos hx).ne'
  have h₂ := (w.pos hy).ne'
  simp only [charK,map_mul,map_zpow₀, Real.log_mul (zpow_ne_zero _ h₁) (zpow_ne_zero _ h₂),
    Real.log_zpow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
  rfl

-- A place at which the target product has modulus different from one separates
-- the pivot from every multiplicative fiber, without rational rank comparison.
private theorem separating {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {b : Z}
    (hh : 0 < Height.logHeight₁ (charK x y b)) :
    ∃ L : V 3 →ₗ[ℂ] ℂ, L (liftZ b) ≠ 0 ∧
      ∀ a c, charK x y a = charK x y c → L (liftZ a) = L (liftZ c) := by
  obtain ⟨w,hw⟩ : ∃ w : AbsoluteValue K ℝ, w (charK x y b) ≠ 1 := by
    by_contra! hf
    simp [Height.logHeight₁_eq_log_mulHeight₁, Height.mulHeight₁_eq,hf] at hh
  refine ⟨logDir x y w,?_,fun a c h => by rw [logDir_lift hx hy,logDir_lift hx hy,h]⟩
  rw [logDir_lift hx hy,Complex.ofReal_ne_zero]
  have hz : 0 < w (charK x y b) := w.pos (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy))
  exact fun h => hw (by rw [← Real.exp_log hz,h,Real.exp_zero])

/-- Under the stated hypotheses, the minors `minorMap b p` are `small` for `f ∘ charK x y`. -/
public theorem fibers {G : Finset Z} (hc : ∀ i, (G.image fun a => a i).card ≤ T) (hT : 0 < T)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (f : K →+* ℂ) {b : Z} {p : Fin 3} (hp : b p ≠ 0)
    (hh : 0 < Height.logHeight₁ (charK x y b)) :
    small G (fun a => minorMap b p (liftZ a)) (fun a => f (charK x y a)) T := by
  obtain ⟨L,hL,he⟩ := separating hx hy hh
  intro H hs W hw hconst
  let W' := W.comap (minorMap b p) ⊓ L.ker
  have hsub : along H liftZ W' := by
    intro a ha c hc
    refine ⟨?_,?_⟩
    · change minorMap b p (liftZ a - liftZ c) ∈ W
      rw [map_sub]; exact hw _ ha _ hc
    · change L (liftZ a - liftZ c) = 0
      rw [map_sub,he a c (f.injective (hconst a ha c hc)),sub_self]
  let g : W' →ₗ[ℂ] W := ((minorMap b p).domRestrict W').codRestrict W (fun v => v.property.1)
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have eq := kernel hp (show minorMap b p v.val = 0 from congrArg Subtype.val hv)
    have hl : L v.val = 0 := v.property.2
    rw [eq,map_smul,smul_eq_mul] at hl
    apply Subtype.ext
    rw [eq,(mul_eq_zero.mp hl).resolve_right hL,zero_smul];rfl
  exact (box_card (fun i => (card_le_card (image_subset_image hs)).trans (hc i)) W' hsub).trans
    (Nat.pow_le_pow_right hT (LinearMap.finrank_le_finrank_of_injective hi))

open Real

/-- The parameters `T`, `l` and `J` of the construction, with their bounds. -/
public structure Params (D L H P E : ℝ) where
  /-- The side parameter. -/
  T : ℕ
  /-- The number of shifts is `2 l + 1`. -/
  l : ℕ
  /-- The order of the jets. -/
  J : ℕ
  tlo : 5000000000 * D * L * P ≤ T
  thi : (T : ℝ) ≤ 5001000000 * D * L * P
  big : 100000000 < T
  slo : 90 * D * H ≤ ((2*l+1 : ℕ) : ℝ)
  shi : ((2*l+1 : ℕ) : ℝ) ≤ 90.12 * D * H
  jlo : 2400000000 * D * P * H ≤ J
  jhi : 2 * (J : ℝ) * L ≤ T * H
  tj : T < J
  err : 2 * ((2*l+1 : ℕ) : ℝ) * T < E

/-- If `1 ≤ D` and `7 ⋅ 10¹⁰ D² < B`, then `26 + 2 log D ≤ 1 + log (2 B)`. -/
public lemma large_log {D B : ℝ} (hd : 1 ≤ D) (h : 70000000000 * D ^ 2 < B) :
    26 + 2 * log D ≤ 1 + log (2 * B) := by
  have h1 : exp 25 < 140000000000 := by
    rw [show (25:ℝ) = (25:ℕ)*1 by norm_num,exp_nat_mul]
    have ht : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
    exact (pow_le_pow_left₀ (exp_pos _).le ht _).trans_lt (by norm_num)
  have hd0 : 0 < D := by linarith
  have h2 := log_le_log (show 0 < exp 25 * D^2 by positivity)
    ((mul_le_mul_of_nonneg_right h1.le (sq_nonneg D)).trans
      (show 140000000000 * D^2 ≤ 2*B by linarith))
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at h2
  push_cast at h2; linarith

/-- The parameters exist under the stated bounds on `D`, `L`, `H`, `P` and `E`. -/
public theorem parameters {D L H P E : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ L) (hh : 24 + 2 * L ≤ H)
    (hp : 0.0256 ≤ P) (he : E = 920483000000 * D ^ 2 * P * L * H) :
    Nonempty (Params D L H P E) := by
  let T := ⌈5000000000 * D * L * P⌉₊
  let l := ⌈45 * D * H⌉₊
  let J := ⌊(T:ℝ)*H/(2*L)⌋₊
  have hh' : 26 ≤ H := by linarith
  have hdl : 1 ≤ D * L := one_le_mul_of_one_le_of_one_le hd hl
  have hdlp : 0.0256 ≤ D * L * P := (le_mul_of_one_le_left (by norm_num) hdl).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hdh : 26 ≤ D*H := hh'.trans (le_mul_of_one_le_left (by positivity) hd)
  have hdph : 0.6656 ≤ D*P*H := by
    have h := mul_le_mul hdh hp (by norm_num) (by positivity)
    linarith
  have ht : 5000000000 * D * L * P ≤ T := Nat.le_ceil _
  have ht' : (T : ℝ) ≤ 5001000000 * D * L * P :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 5000000000 * D * L * P)).le.trans (by linarith)
  have hb : 100000000 < (T:ℝ) := by linarith
  have hlo := Nat.le_ceil (45 * D * H)
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 45 * D * H)
  have hs : ((2*l+1 : ℕ) : ℝ) ≤ 90.12 * D * H := by
    push_cast; unfold l; linarith
  have hJ : (T:ℝ)*H < (J+1:ℝ)*(2*L) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨⟨T,l,J,ht,ht',by exact_mod_cast hb,?_,hs,?_,?_,?_,?_⟩⟩
  · push_cast; unfold l; linarith
  · apply le_of_mul_le_mul_right _ (show 0 < L by positivity)
    linarith only [hJ,mul_le_mul_of_nonneg_right ht (show 0 ≤ H by positivity),
      mul_le_mul_of_nonneg_right hdph (show 0 ≤ L by positivity),hl]
  · have hf := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp
      (Nat.floor_le (by positivity : 0 ≤ (T:ℝ)*H/(2*L)))
    unfold J; linarith
  · have hj : (T:ℝ)+1 < (J:ℝ)+1 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2 * L by positivity)
      linarith only [hJ, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg T), hb,
        mul_le_mul_of_nonneg_right ht (show 0 ≤ (1:ℝ) by norm_num),
        mul_le_mul_of_nonneg_left (show 0.0256 ≤ D * P by nlinarith) (show 0 ≤ L by positivity),hl]
    exact_mod_cast (lt_of_add_lt_add_right hj)
  · have hm := mul_le_mul hs ht' (Nat.cast_nonneg T) (by positivity)
    have hz : 0 < D^2 * P * L * H := by positivity
    linarith

variable (T : ℕ) (A : Fin 3 → ℝ)

/-- The last value `⌊T / (100 A i)⌋₊` of the `i`-th coordinate on the box. -/
@[expose] public def corner (i : Fin 3) : ℕ := ⌊(T:ℝ) / (100 * A i)⌋₊

/-- The box of integer vectors `a` with `0 ≤ a i ≤ corner T A i`. -/
@[expose] public def rect : Finset Z := Fintype.piFinset (fun i => Icc 0 (corner T A i : ℤ))

/-- Membership in `rect T A`. -/
public lemma mem_rect (a : Z) : a ∈ rect T A ↔ ∀ i, 0 ≤ a i ∧ a i ≤ corner T A i := by
  simp [rect,Fintype.mem_piFinset]

private lemma rect_card : (rect T A).card = ∏ i, (corner T A i + 1) := by
  simp [rect,Fintype.card_piFinset, Int.card_Icc]

/-- If `0 < T` and every `0.16 ≤ A i`, each coordinate takes at most `T` values on `rect T A`. -/
public lemma sides (hT : 0 < T) (ha : ∀ i, 0.16 ≤ A i) (i) :
    ((rect T A).image fun v => v i).card ≤ T := by
  have hsub : ((rect T A).image fun v => v i) ⊆ Icc 0 (corner T A i : ℤ) := by
    rintro _ h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ((mem_rect T A _).mp hv i)
  apply le_trans (card_le_card hsub)
  have hpos := ha i
  have h : corner T A i < T := by
    unfold corner; rw [Nat.floor_lt (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    exact lt_mul_of_one_lt_right (by positivity) (by linarith)
  simpa [Int.card_Icc] using h

private lemma volume (ha : ∀ i, 0.16 ≤ A i) :
    (T:ℝ)^3 ≤ ((rect T A).card:ℝ) * (1000000 * ∏ i, A i) := by
  have h (i) : (T:ℝ) ≤ ((corner T A i:ℝ)+1) * (100 * A i) := by
    have hi := ha i
    exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  have hm := Finset.prod_le_prod₀ (s := univ) (fun _ _ => Nat.cast_nonneg (α := ℝ) T)
    (fun i _ => h i)
  rw [rect_card, Nat.cast_prod]
  simpa [prod_mul_distrib,show (100:ℝ)^3 = 1000000 by norm_num] using hm

/-- Under the stated bounds, `4 (2 l + 1) T³ < J |rect T A|`, as `thin` needs. -/
public lemma rect_enough {D L H P E : ℝ} (R : Params D L H P E) (hd : 1 ≤ D) (hh : 26 ≤ H)
    (hp : 0.0256 ≤ P) (ha : ∀ i, 0.16 ≤ A i) (hP : ∏ i, A i = 6.29 * P) :
    4*(2*R.l+1)*R.T^3 < R.J * (rect R.T A).card := by
  have ht : 0 < (R.T : ℝ) := by exact_mod_cast (show 0 < R.T by have := R.big; omega)
  have hj : 4 * ((2*R.l+1 : ℕ) : ℝ) * (1000000 * ∏ i, A i) < R.J := by
    rw [hP]
    linarith only [R.jlo,mul_le_mul_of_nonneg_right R.shi (show 0 ≤ P by positivity),
      show 0 < D*P*H by positivity]
  have hp' : 0 < 1000000 * ∏ i, A i := by rw [hP]; positivity
  have h : 4 * ((2*R.l+1 : ℕ) : ℝ) * (R.T:ℝ)^3 < (R.J:ℝ) * (rect R.T A).card := by
    apply lt_of_mul_lt_mul_right _ hp'.le
    linarith only [mul_lt_mul_of_pos_right hj (pow_pos ht 3),
      mul_le_mul_of_nonneg_left (volume R.T A ha) (Nat.cast_nonneg (α := ℝ) R.J)]
  exact_mod_cast h

end MatveevTwoLogsComplex.Internal.Grid

namespace MatveevTwoLogsComplex.Internal.Grid
open Module Matrix

/-- A matrix with linearly independent rows has a nonsingular square submatrix. -/
public lemma select {α β : Type} [Fintype α] [DecidableEq α] [Finite β] (M : Matrix α β ℂ)
    (h : LinearIndependent ℂ M.row) : ∃ j : α → β, (M.submatrix id j).det ≠ 0 := by
  classical
  let := Fintype.ofFinite β
  obtain ⟨r, c, hc⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq M h.rank_matrix
  let e := Equiv.ofBijective r
    (Fintype.bijective_iff_injective_and_card r |>.mpr ⟨r.injective, Fintype.card_fin _⟩)
  refine ⟨c ∘ e.symm, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix, Function.id_comp,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact hc.ne_zero

end MatveevTwoLogsComplex.Internal.Grid

end
