/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A rational transformation with two quintic centres

For finite `σ`, let `s` be a polynomial in the fixed coordinates with `s ≠ 0` and `s + 1 ≠ 0`. In
the two charts write `w = N/E` and `r = 1 + d*w`. The substitution sends `(d,c,U)` to
`(r*(1-c*w), w/r², U*r)` and fixes the other coordinates.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

section Equations

variable {A : Type*} [CommRing A]

/-- Numerator of the ratio on the `(d,c,U)` chart, with `H = s * U ^ 5`. -/
def N (a d c H : A) : A := H + a*d^2 - c*(1+a*d)

/-- Denominator of the ratio on the `(d,c,U)` chart, with `H = s * U ^ 5`. -/
def E (a d c H : A) : A := (1-d)*H + c*(a*d^2-c)

/-- Numerator of the ratio on the `(x,v,u)` chart, with `h = s*u^5`. -/
def F (a x v h : A) : A := v^3*h + v*x - a*(x-1)

/-- Denominator of the ratio on the `(x,v,u)` chart, with `h = s*u^5`. -/
def D (a x v h : A) : A := v*x^2 + v^2*h - a*(x-1)

/-- The cubic obtained from both base loci after eliminating the fifth powers. -/
def cubic (a x y : A) : A := y^2 + (a-(1+a)*x)*y + a*x^2*(x-1)

/-- The equations `D = F = 0` give the cubic at `y = x²v`. -/
theorem cubic_left (a x v h : A) :
    cubic a x (x^2*v) = x^2*(v*D a x v h - F a x v h) := by
  unfold cubic D F
  ring

/-- The equations `E = N = 0` give the same cubic at `x = 1-d`, `y = c-ad`. -/
theorem cubic_right (a d c H : A) :
    cubic a (1-d) (c-a*d) = (1-d)*N a d c H - E a d c H := by
  unfold cubic N E
  ring

/-- The second fifth-power parameter on the cubic is the square of the first, up to `v⁵`. -/
theorem square_parameter (a x v h : A) (hF : F a x v h = 0) (hD : D a x v h = 0) :
    let d := 1-x
    let c := x^2*v + a*d
    N a d c (v^5*h^2) = 0 ∧ E a d c (v^5*h^2) = 0 := by
  intro d c
  have hc : c = -(v^2*h) := by
    have hp : c + v^2*h = D a x v h := by unfold c d D; ring
    exact eq_neg_of_add_eq_zero_left (hp.trans hD)
  have hN : N a d c (v^5*h^2) = 0 := by
    have h₁ : v^5*h^2 = v*c^2 := by rw [hc]; ring
    have h₂ : N a d c (v*c^2) = (x+c)*(v*D a x v h - F a x v h) := by
      unfold N D F c d
      ring
    rw [h₁, h₂, hD, hF, mul_zero, sub_zero, mul_zero]
  refine ⟨hN, ?_⟩
  have he := cubic_right a d c (v^5*h^2)
  rw [show 1-d = x by unfold d; ring, show c-a*d = x^2*v by unfold c; ring,
    cubic_left a x v h, hN, hF, hD] at he
  simpa using he

private def denNum (a d c H : A) : A :=
  let n := N a d c H
  let e := E a d c H
  let p := e + d*n
  let q := e - c*n
  n*q^2 + n^2*H*p - a*e*(p*q - e^2)

end Equations

section Change

variable {K : Type*} [Field K]

private theorem invert (a d c U s : K) (hN : N a d c (s * U ^ 5) ≠ 0)
    (hE : E a d c (s * U ^ 5) ≠ 0) (hp : E a d c (s * U ^ 5) + d * N a d c (s * U ^ 5) ≠ 0)
    (hD : denNum a d c (s * U ^ 5) ≠ 0) :
    let w := N a d c (s * U ^ 5) / E a d c (s * U ^ 5)
    let r := 1+d*w
    let x := r*(1-c*w)
    let v := w/r^2
    let u := U*r
    let l := F a x v (s*u^5) / D a x v (s*u^5)
    D a x v (s*u^5) ≠ 0 ∧ l ≠ 0 ∧ v ≠ 0 ∧ l*u = U ∧ l*(1-l)/v = d ∧
      l^2*(1-l*x)/v = c := by
  intro w r x v u l
  let H := s * U ^ 5
  let n := N a d c H
  let e := E a d c H
  let p := e+d*n
  let q := e-c*n
  have hr' : r = p/e := by
    change 1 + d*(n/e) = (e+d*n)/e
    have he : e ≠ 0 := hE
    field_simp
  have he : e ≠ 0 := hE
  have hp' : p ≠ 0 := hp
  have hr : r ≠ 0 := hr' ▸ div_ne_zero hp' he
  have hw : w ≠ 0 := div_ne_zero hN hE
  have hx : x = p*q/e^2 := by
    change r*(1-c*(n/e)) = p*(e-c*n)/e^2
    rw [hr']
    field_simp
  have hv : v = n*e/p^2 := by
    change n/e/r^2 = _
    rw [hr']
    field_simp
  have hd : D a x v (s*u^5) ≠ 0 := by
    have hd' : D a x v (s*u^5) * e^3 = denNum a d c H := by
      change (v*x^2 + v^2*(s*(U*r)^5) - a*(x-1)) * e^3 =
        n*q^2 + n^2*(s * U ^ 5)*p - a*e*(p*q - e^2)
      rw [hx, hv, hr']
      field_simp
    exact left_ne_zero_of_mul (hd' ▸ hD : D a x v (s*u^5) * e^3 ≠ 0)
  have hl : l = 1/r := by
    have hwE : w*E a d c H = N a d c H := div_mul_cancel₀ _ he
    have hrel : r * F a x v (s*u^5) - D a x v (s*u^5) = w^2 * (w*E a d c H - N a d c H) := by
      dsimp only [F, D, x, u, v, E, N, H]
      field_simp
      rw [show r = 1+d*w from rfl]
      ring
    rw [hwE, sub_self, mul_zero, sub_eq_zero] at hrel
    exact (div_eq_div_iff hd hr).mpr (by rw [one_mul, mul_comm, hrel])
  refine ⟨hd, by rw [hl]; exact div_ne_zero one_ne_zero hr,
    div_ne_zero hw (pow_ne_zero _ hr), ?_, ?_, ?_⟩
  · rw [hl, show u = U*r from rfl]
    field_simp
  · rw [hl, show v = w/r^2 from rfl]
    field_simp
    dsimp only [r]
    ring
  · rw [hl, show v = w/r^2 from rfl, show x = r*(1-c*w) from rfl]
    field_simp
    ring

end Change

open MvPolynomial

variable {k σ : Type} [Field k]

/-- The variables of the rational map, with `σ` indexing the fixed parameters. -/
abbrev Vars (σ : Type) := Fin 3 ⊕ σ

/-- The ambient rational function field. -/
abbrev Ambient (k σ : Type) [Field k] := FractionRing (MvPolynomial (Vars σ) k)

/-- A coordinate viewed in the rational function field. -/
private def coord (k : Type) [Field k] (i : Vars σ) : Ambient k σ :=
  algebraMap (MvPolynomial (Vars σ) k) _ (X i)

/-- A polynomial in the fixed parameters, viewed as an element of the ambient field. -/
private def param (s : MvPolynomial σ k) : Ambient k σ := aeval (coord k ∘ Sum.inr) s

private theorem generic_nonzero (a : k) (s : MvPolynomial σ k) (hs : s ≠ 0)
    (hs' : s + 1 ≠ 0) :
    let b := algebraMap k (Ambient k σ) a
    let d := coord k (Sum.inl (0 : Fin 3)) (σ := σ)
    let c := coord k (Sum.inl (1 : Fin 3)) (σ := σ)
    let U := coord k (Sum.inl (2 : Fin 3)) (σ := σ)
    let H := param s * U^5
    N b d c H ≠ 0 ∧ E b d c H ≠ 0 ∧ E b d c H + d*N b d c H ≠ 0 ∧ denNum b d c H ≠ 0 := by
  let M := MvPolynomial (Vars σ) k
  let ι : M →ₐ[k] Ambient k σ := IsScalarTower.toAlgHom k M _
  let z : Vars σ → MvPolynomial σ k := Sum.elim ![0, 0, 1] X
  let π : M →ₐ[k] MvPolynomial σ k := aeval z
  let d₀ : M := X (.inl 0)
  let c₀ : M := X (.inl 1)
  let U₀ : M := X (.inl 2)
  let H₀ : M := rename (Sum.inr : σ → Vars σ) s * U₀^5
  have hπ : π H₀ = s := by
    have hU : π U₀ = 1 := aeval_X z (.inl 2)
    have hs₀ : π (rename (Sum.inr : σ → Vars σ) s) = s := by
      have heq : π.comp (rename (Sum.inr : σ → Vars σ)) = AlgHom.id k (MvPolynomial σ k) := by
        ext i : 1
        rw [AlgHom.comp_apply, rename_X]
        exact aeval_X (R := k) z (.inr i)
      exact DFunLike.congr_fun heq s
    dsimp only [H₀]
    rw [map_mul, hs₀, map_pow, hU, one_pow, mul_one]
  have hd : π d₀ = 0 := aeval_X z (.inl 0)
  have hc : π c₀ = 0 := aeval_X z (.inl 1)
  have hι : ι H₀ = param s * coord k (σ := σ) (.inl 2)^5 := by
    have hιs : ι (rename (Sum.inr : σ → Vars σ) s) = param s := by
      have heq : ι.comp (rename (Sum.inr : σ → Vars σ)) = aeval (coord k ∘ Sum.inr) := by
        ext i
        rw [AlgHom.comp_apply, rename_X, aeval_X]
        rfl
      exact DFunLike.congr_fun heq s
    rw [show H₀ = _ from rfl, map_mul, map_pow, hιs]
    rfl
  let P : M := N (C a) d₀ c₀ H₀ * (E (C a) d₀ c₀ H₀ *
    ((E (C a) d₀ c₀ H₀ + d₀*N (C a) d₀ c₀ H₀) * denNum (C a) d₀ c₀ H₀))
  have hP : π P ≠ 0 := by
    have hfact : s*s^2 + s^2*s*s = s^3*(s+1) := by ring
    simp [P, denNum, N, E, hπ, hd, hc, hfact, hs, hs', ← sq]
  have hP' : ι P ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective M _)).mpr
    (ne_zero_of_map hP)
  have ha : ι (C a) = algebraMap k (Ambient k σ) a := ι.commutes a
  dsimp only
  simp only [P, denNum, N, E, map_mul, map_add, map_sub, map_pow, map_one, hι, ha,
    mul_ne_zero_iff] at hP'
  exact hP'

private theorem lift_apply {A L : Type} [CommRing A] [Field L] [Algebra k A] [Algebra A L]
    [IsFractionRing A L] [Algebra k L] [IsScalarTower k A L] {g : A →ₐ[k] L}
    (hg : Function.Injective g) (x : A) :
    IsFractionRing.liftAlgHom (K := L) hg (algebraMap A L x) = g x := by
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

private theorem aut_of_generators {ι : Type} [Finite ι]
    (z : ι → FractionRing (MvPolynomial ι k)) (hz : IntermediateField.adjoin k (Set.range z) = ⊤) :
    ∃ e : FractionRing (MvPolynomial ι k) ≃ₐ[k] FractionRing (MvPolynomial ι k),
      ∀ i, e (algebraMap (MvPolynomial ι k) _ (X i)) = z i := by
  let M := MvPolynomial ι k
  let L := FractionRing M
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) L := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [hz]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k L))⟩
  let inc : M →ₐ[k] L := IsScalarTower.toAlgHom k M L
  have hx : AlgebraicIndependent k (inc ∘ X) :=
    (algebraicIndependent_X ι k).map (f := inc) (IsFractionRing.injective M L).injOn
  have hZ := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k z
    hx.cardinalMk_le_trdeg
  have hInj := algebraicIndependent_iff_injective_aeval.mp hZ.1
  let φ : L →ₐ[k] L := IsFractionRing.liftAlgHom hInj
  have hφ (i : ι) : φ (algebraMap M L (X i)) = z i :=
    (lift_apply (g := aeval z) hInj (X i)).trans (aeval_X z i)
  have hsurj : Function.Surjective φ := by
    have hle : IntermediateField.adjoin k (Set.range z) ≤ φ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
      exact fun i => ⟨_, hφ i⟩
    rw [hz] at hle
    exact fun y => AlgHom.mem_fieldRange.mp (hle (IntermediateField.mem_top))
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, hφ⟩

/-- For finite `σ`, `s ≠ 0` and `s + 1 ≠ 0`, the rational substitution is invertible and fixes the
remaining coordinates. -/
private theorem exists_equiv [Finite σ] (a : k) (s : MvPolynomial σ k) (hs : s ≠ 0)
    (hs' : s + 1 ≠ 0) :
    let b := algebraMap k (Ambient k σ) a
    let d := coord k (Sum.inl 0) (σ := σ)
    let c := coord k (Sum.inl 1) (σ := σ)
    let U := coord k (Sum.inl 2) (σ := σ)
    let H := param s * U^5
    let w := N b d c H / E b d c H
    let r := 1 + d*w
    ∃ e : Ambient k σ ≃ₐ[k] Ambient k σ,
      (∀ i, e (coord k (Sum.inr i)) = coord k (Sum.inr i)) ∧ e d = r*(1-c*w) ∧
      e c = w/r^2 ∧ e U = U*r := by
  intro b d c U H w r
  let x := r*(1-c*w)
  let v := w/r^2
  let u := U*r
  let z : Vars σ → Ambient k σ := Sum.elim ![x,v,u] (coord k ∘ Sum.inr)
  let B := IntermediateField.adjoin k (Set.range z)
  have hz (i : Vars σ) : z i ∈ B := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hx : x ∈ B := hz (.inl 0)
  have hv : v ∈ B := hz (.inl 1)
  have hu : u ∈ B := hz (.inl 2)
  have hb : b ∈ B := B.algebraMap_mem a
  have hsB : param s ∈ B := by
    suffices ∀ p : MvPolynomial σ k, param p ∈ B from this s
    intro p
    unfold param
    induction p using MvPolynomial.induction_on with
    | C m => rw [aeval_C]; exact B.algebraMap_mem m
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hz (.inr i))
  let l := F b x v (param s*u^5) / D b x v (param s*u^5)
  have hl : l ∈ B := by
    have hm := B.mul_mem hsB (B.pow_mem hu 5)
    have hsub := B.mul_mem hb (B.sub_mem hx B.one_mem)
    exact B.div_mem (B.sub_mem (B.add_mem (B.mul_mem (B.pow_mem hv 3) hm)
      (B.mul_mem hv hx)) hsub) (B.sub_mem (B.add_mem (B.mul_mem hv (B.pow_mem hx 2))
        (B.mul_mem (B.pow_mem hv 2) hm)) hsub)
  obtain ⟨hn, he, hp, hD⟩ := generic_nonzero a s hs hs'
  obtain ⟨_, _, _, eU, ed, ec⟩ := invert b d c U (param s) hn he hp hD
  have hall (i : Vars σ) : coord k i ∈ B := by
    rcases i with i | i
    · fin_cases i
      · change d ∈ B
        rw [← ed]
        exact B.div_mem (B.mul_mem hl (B.sub_mem B.one_mem hl)) hv
      · change c ∈ B
        rw [← ec]
        exact B.div_mem (B.mul_mem (B.pow_mem hl 2) (B.sub_mem B.one_mem (B.mul_mem hl hx))) hv
      · change U ∈ B
        rw [← eU]
        exact B.mul_mem hl hu
    · exact hz (.inr i)
  have htop : B = ⊤ := by
    let M := MvPolynomial (Vars σ) k
    let ι : M →ₐ[k] Ambient k σ := IsScalarTower.toAlgHom k M _
    have hmem (p : MvPolynomial (Vars σ) k) : ι p ∈ B := by
      induction p using MvPolynomial.induction_on with
      | C m => rw [show ι (C m) = _ from ι.commutes m]; exact B.algebraMap_mem m
      | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact B.mul_mem hp (hall i)
    apply top_unique
    intro y _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective M y
    exact B.div_mem (hmem p) (hmem q)
  obtain ⟨e, he⟩ := aut_of_generators z htop
  exact ⟨e, fun i => he (.inr i), he (.inl 0), he (.inl 1), he (.inl 2)⟩

section Map

/-- The coordinate algebra of either side of the transformation. -/
abbrev CoordRing (k σ : Type) [Field k] := MvPolynomial (Vars σ) k

/-- The two sets of rational coordinates satisfy inverse formulas with ratios `g/f` and `p/q`. -/
def Related {L : Type} [Field L] (i j : CoordRing k σ →+* L) (f g p q : CoordRing k σ) : Prop :=
  (∀ a, j (C a) = i (C a)) ∧ (∀ t, j (X (.inr t)) = i (X (.inr t))) ∧
  let d := i (X (.inl 0))
  let c := i (X (.inl 1))
  let U := i (X (.inl 2))
  let x := j (X (.inl 0))
  let v := j (X (.inl 1))
  let u := j (X (.inl 2))
  let w := i g / i f
  let r := 1 + d * w
  let l := j p / j q
  x = r * (1 - c * w) ∧ v = w / r ^ 2 ∧ u = U * r ∧
  d = l * (1 - l) / v ∧ c = l ^ 2 * (1 - l * x) / v ∧ U = l * u

/-- Apply a field isomorphism to both sets of coordinates. -/
theorem Related.map {L : Type} [Field L] [Algebra k L] {i j : CoordRing k σ →+* L}
    {f g p q : CoordRing k σ} (h : Related i j f g p q) (e : L ≃ₐ[k] L) :
    Related (e.toRingEquiv.toRingHom.comp i) (e.toRingEquiv.toRingHom.comp j) f g p q := by
  obtain ⟨hC, hX, hx, hv, hu, hd, hc, hU⟩ := h
  have hx' := congrArg e hx
  have hv' := congrArg e hv
  have hu' := congrArg e hu
  have hd' := congrArg e hd
  have hc' := congrArg e hc
  have hU' := congrArg e hU
  simp only [map_mul, map_pow, map_div₀, map_add, map_sub, map_one] at hx' hv' hu' hd' hc' hU'
  exact ⟨fun a => congrArg e (hC a), fun t => congrArg e (hX t), hx', hv', hu', hd', hc', hU'⟩

/-- Evaluate one of the four chart polynomials in the fixed twist and the three variables. -/
def form (L : CoordRing k σ → CoordRing k σ → CoordRing k σ → CoordRing k σ → CoordRing k σ)
    (a : k) (s : MvPolynomial σ k) : CoordRing k σ :=
  L (C a) (X (.inl 0)) (X (.inl 1)) (rename Sum.inr s * X (.inl 2) ^ 5)

/-- For finite `σ`, `s ≠ 0` and `s + 1 ≠ 0`, an ambient field automorphism relates the two charts
by the prescribed formulas. -/
theorem exists_related_equiv [Finite σ] (a : k) (s : MvPolynomial σ k) (hs : s ≠ 0)
    (hs' : s + 1 ≠ 0) :
    let i := algebraMap (CoordRing k σ) (Ambient k σ)
    ∃ e : Ambient k σ ≃ₐ[k] Ambient k σ, Related i (e.toRingEquiv.toRingHom.comp i)
      (form E a s) (form N a s) (form F a s) (form D a s) := by
  intro i
  obtain ⟨e, hcoord, he₀, he₁, he₂⟩ := exists_equiv a s hs hs'
  let j := e.toRingEquiv.toRingHom.comp i
  let b := algebraMap k (Ambient k σ) a
  let d := i (X (.inl 0))
  let c := i (X (.inl 1))
  let U := i (X (.inl 2))
  let H := param s * U ^ 5
  let w := N b d c H / E b d c H
  let r := 1 + d * w
  let x := r * (1 - c * w)
  let v := w / r ^ 2
  let u := U * r
  have hC (a : k) : j (C a) = i (C a) := e.commutes a
  have hX (t : σ) : j (X (.inr t)) = i (X (.inr t)) := hcoord t
  have hiC : i (C a) = b := rfl
  have hjC : j (C a) = b := (hC a).trans hiC
  have hiS : i (rename Sum.inr s) = param s := by
    have h : (IsScalarTower.toAlgHom k (CoordRing k σ) (Ambient k σ)).comp
        (rename (Sum.inr : σ → Vars σ)) = aeval (coord k ∘ Sum.inr) := by
      ext t
      rw [AlgHom.comp_apply, rename_X, aeval_X]
      rfl
    exact DFunLike.congr_fun h s
  have hjS : j (rename Sum.inr s) = param s := by
    have h : j.comp (rename (Sum.inr : σ → Vars σ)).toRingHom =
        i.comp (rename (Sum.inr : σ → Vars σ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_C, hC]
      · intro t
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_X, hX]
    exact (DFunLike.congr_fun h s).trans hiS
  have hx : j (X (.inl 0)) = x := he₀
  have hv : j (X (.inl 1)) = v := he₁
  have hu : j (X (.inl 2)) = u := he₂
  have hw : i (form N a s) / i (form E a s) = w := by
    simp only [form, N, E, map_add, map_sub, map_mul, map_pow, map_one, hiS, hiC]
    rfl
  have hl : j (form F a s) / j (form D a s) =
      F b x v (param s * u ^ 5) / D b x v (param s * u ^ 5) := by
    simp only [form, F, D, map_add, map_sub, map_mul, map_pow, map_one, hjS, hjC, hx, hv, hu]
  obtain ⟨hn, he, hp, hD⟩ := generic_nonzero a s hs hs'
  obtain ⟨_, _, _, eU, ed, ec⟩ := invert b d c U (param s) hn he hp hD
  refine ⟨e, hC, hX, ?_⟩
  change let l := j (form F a s) / j (form D a s)
         let w' := i (form N a s) / i (form E a s)
         let r' := 1 + d * w'
         j (X (.inl 0)) = r' * (1 - c * w') ∧ j (X (.inl 1)) = w' / r' ^ 2 ∧
           j (X (.inl 2)) = U * r' ∧ d = l * (1-l) / j (X (.inl 1)) ∧
           c = l ^ 2 * (1 - l * j (X (.inl 0))) / j (X (.inl 1)) ∧ U = l * j (X (.inl 2))
  dsimp only
  rw [hw, hl, hx, hv, hu]
  exact ⟨rfl, rfl, rfl, ed.symm, ec.symm, eU.symm⟩

end Map

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
