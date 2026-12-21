/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.PowerSeries.Order
public import MathlibExt.RingTheory.FormalGroup.CoordinateChange
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Series of multiplication and height of a formal group law

The multiplication-by-`n` series is the `n`-fold sum of the variable in the existing
`FormalGroup.Point` monoid. Height reads the order of the multiplication-by-`p` series in
characteristic `p`, giving the zero series infinite height.

## References

- N. P. Strickland, *Formal Schemes and Formal Groups*, §7.1.
-/

namespace FormalGroup

variable {R : Type*} [CommRing R]

private noncomputable def variablePoint (F : FormalGroup R) : F.Point Unit :=
  ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩

/-- The multiplication-by-`n` series `[n]_F(X)` of a one-dimensional formal group law. -/
public noncomputable def nSeries (F : FormalGroup R) (n : ℕ) : PowerSeries R :=
  let point : F.Point Unit := n • variablePoint F
  point.val

@[simp]
public lemma nSeries_zero (F : FormalGroup R) : F.nSeries 0 = 0 := by
  simp [nSeries]

@[simp]
public lemma nSeries_one (F : FormalGroup R) : F.nSeries 1 = PowerSeries.X := by
  change ((1 : ℕ) • variablePoint F : F.Point Unit).val = PowerSeries.X
  rw [one_nsmul]
  rfl

/-- The multiplication series is admissible as an input to substitution. -/
public lemma hasSubst_nSeries (F : FormalGroup R) (n : ℕ) :
    PowerSeries.HasSubst (F.nSeries n) :=
  let point : F.Point Unit := n • variablePoint F
  point.prop

/-- The successor multiplication series is obtained by adding the variable using `F`. -/
public lemma nSeries_succ (F : FormalGroup R) (n : ℕ) :
    F.nSeries (n + 1) = F.toPowerSeries.subst ![F.nSeries n, PowerSeries.X] := by
  simp only [nSeries, succ_nsmul, add_apply]
  rfl

private lemma hasSubst_pair {σ : Type*} {a b : MvPowerSeries σ R}
    (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b) :
    MvPowerSeries.HasSubst (![a, b] : Fin 2 → MvPowerSeries σ R) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
  intro i
  fin_cases i
  · exact ha
  · exact hb

/-- Substitute a pair of admissible series, followed by an admissible change of variables. -/
private lemma subst_pair_comp {σ τ : Type*} {a b : MvPowerSeries σ R}
    (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b)
    {c : σ → MvPowerSeries τ R} (hc : MvPowerSeries.HasSubst c)
    (f : MvPowerSeries (Fin 2) R) :
    (f.subst ![a, b]).subst c = f.subst ![a.subst c, b.subst c] := by
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair ha hb) hc]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Substitution of admissible series is an additive map between groups of formal points. -/
private noncomputable def substPoint (F : FormalGroup R) {σ τ : Type*}
    {c : σ → MvPowerSeries τ R} (hc : MvPowerSeries.HasSubst c) : F.Point σ →+ F.Point τ where
  toFun x := ⟨x.val.subst c, MvPowerSeries.IsNilpotent_subst hc x.prop⟩
  map_zero' := by
    apply Subtype.ext
    change MvPowerSeries.subst c (0 : MvPowerSeries σ R) = 0
    rw [← MvPowerSeries.coe_substAlgHom hc, map_zero]
  map_add' x y := Subtype.ext (subst_pair_comp x.prop y.prop hc F.toPowerSeries)

/-- Evaluating `[n]_F` at an admissible point computes its `n`-fold sum. -/
private lemma nSeries_apply (F : FormalGroup R) {σ : Type*} (x : F.Point σ) (n : ℕ) :
    PowerSeries.subst x.val (F.nSeries n) = (n • x : F.Point σ).val := by
  let f := substPoint F x.prop.const
  have h : f (variablePoint F) = x := Subtype.ext (PowerSeries.subst_X x.prop)
  change (f (n • variablePoint F)).val = _
  rw [map_nsmul, h]

private lemma subst_series_comp {σ τ : Type*} {a : MvPowerSeries σ R}
    (ha : PowerSeries.HasSubst a) {b : σ → MvPowerSeries τ R}
    (hb : MvPowerSeries.HasSubst b) (f : PowerSeries R) :
    (PowerSeries.subst a f).subst b = PowerSeries.subst (a.subst b) f := by
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply ha.const hb]
  rfl

/-- A formal-group homomorphism induces an additive map on admissible points. -/
private noncomputable def pointMap {F G : FormalGroup R} (u : LawHom F G) (σ : Type*) :
    F.Point σ →+ G.Point σ where
  toFun x := ⟨PowerSeries.subst x.val u.series,
    MvPowerSeries.IsNilpotent_subst x.prop.const
      (PowerSeries.HasSubst.of_constantCoeff_zero' u.constantCoeff_series)⟩
  map_zero' := Subtype.ext (PowerSeries.subst_zero_of_constantCoeff_zero u.constantCoeff_series)
  map_add' x y := Subtype.ext (by
    let a := ![x.val, y.val]
    have ha : MvPowerSeries.HasSubst a := hasSubst_pair x.prop y.prop
    have hF : PowerSeries.HasSubst F.toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
    have hX (i : Fin 2) : PowerSeries.HasSubst (LawHom.substX i u.series) :=
      MvPowerSeries.IsNilpotent_subst (PowerSeries.HasSubst.X i).const
        (PowerSeries.HasSubst.of_constantCoeff_zero' u.constantCoeff_series)
    have specialize := congrArg (MvPowerSeries.subst a) u.comm
    rw [subst_series_comp hF ha, subst_pair_comp (hX 0) (hX 1) ha] at specialize
    change PowerSeries.subst (F.toPowerSeries.subst a) u.series =
      G.toPowerSeries.subst ![PowerSeries.subst x.val u.series, PowerSeries.subst y.val u.series]
    rw [specialize]
    have evalX (i : Fin 2) :
        (LawHom.substX i u.series).subst a = PowerSeries.subst (a i) u.series := by
      unfold LawHom.substX
      rw [subst_series_comp (PowerSeries.HasSubst.X i) ha, MvPowerSeries.subst_X ha]
    rw [evalX, evalX]
    rfl)

/-- A homomorphism intertwines the multiplication-by-`n` series of the two laws. -/
public lemma LawHom.nSeries_comm {F G : FormalGroup R} (u : LawHom F G) (n : ℕ) :
    PowerSeries.subst (F.nSeries n) u.series = PowerSeries.subst u.series (G.nSeries n) := by
  let f := pointMap u Unit
  have heval : (f (variablePoint F)).val = u.series := PowerSeries.X_subst u.series
  have hn := nSeries_apply G (f (variablePoint F)) n
  rw [heval, ← map_nsmul] at hn
  exact hn.symm

/-- In the additive law, multiplication by `n` is the ordinary additive multiple of `X`. -/
public lemma nSeries_additive (n : ℕ) :
    (𝔾ₐ (R := R)).nSeries n = n • (PowerSeries.X : PowerSeries R) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := hasSubst_pair ((𝔾ₐ (R := R)).hasSubst_nSeries n) PowerSeries.HasSubst.X'
      rw [nSeries_succ]
      change MvPowerSeries.subst ![(𝔾ₐ (R := R)).nSeries n, PowerSeries.X]
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) = _
      rw [MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
      change (𝔾ₐ (R := R)).nSeries n + PowerSeries.X = _
      rw [ih, succ_nsmul]

/-- In the multiplicative law, multiplication by `n` is the series `(1 + X)^n - 1`. -/
public lemma nSeries_multiplicative (n : ℕ) :
    (𝔾ₘ (R := R)).nSeries n = (1 + PowerSeries.X : PowerSeries R) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := hasSubst_pair ((𝔾ₘ (R := R)).hasSubst_nSeries n) PowerSeries.HasSubst.X'
      rw [nSeries_succ]
      change MvPowerSeries.subst ![(𝔾ₘ (R := R)).nSeries n, PowerSeries.X]
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
      simp only [MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs]
      change (𝔾ₘ (R := R)).nSeries n + PowerSeries.X +
        (𝔾ₘ (R := R)).nSeries n * PowerSeries.X = _
      rw [ih, pow_succ]
      ring

/-- The height parameter of a formal group law. It is infinite when the multiplication-by-`p`
series vanishes and otherwise is `Nat.log p` of its order (the floor of the base-`p` logarithm
for `1 < p`). For a commutative law over a field of prime characteristic `p`, see `height_spec`. -/
public noncomputable def height (F : FormalGroup R) (p : ℕ) : ℕ∞ :=
  open Classical in
  if F.nSeries p = 0 then ⊤ else (Nat.log p (F.nSeries p).order.toNat : ℕ∞)

/-- A formal group law has infinite height exactly when its `p`-series vanishes. -/
public lemma height_eq_top_iff (F : FormalGroup R) (p : ℕ) :
    F.height p = ⊤ ↔ F.nSeries p = 0 := by
  classical
  by_cases h : F.nSeries p = 0 <;> simp [height, h]

/-- If `1 < p` and the first nonzero degree of the `p`-series is `p^n`, its height is `n`. -/
public lemma height_eq_of_order_eq_pow (F : FormalGroup R) {p n : ℕ} (hp : 1 < p)
    (horder : (F.nSeries p).order = (↑(p ^ n) : ℕ∞)) : F.height p = n := by
  classical
  have h : F.nSeries p ≠ 0 := by
    intro hz
    have ht : (↑(p ^ n) : ℕ∞) = ⊤ := horder.symm.trans (PowerSeries.order_eq_top.mpr hz)
    exact ENat.natCast_ne_top (p ^ n) ht
  have log_order : Nat.log p (F.nSeries p).order.toNat = n := by
    rw [horder, ENat.toNat_natCast, Nat.log_pow hp]
  unfold height
  rw [ite_eq_right h, log_order]

private lemma order_subst_of_ne_zero [IsDomain R] {f g : PowerSeries R}
    (hf : f ≠ 0) (hg : g.constantCoeff = 0) :
    PowerSeries.order (f.subst g) = f.order.toNat • g.order := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hunit : PowerSeries.order (f.divXPowOrder.subst g) = 0 := by
    by_contra h
    have h0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h
    change MvPowerSeries.constantCoeff (f.divXPowOrder.subst g) = 0 at h0
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
    exact hf (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h0)
  calc
    _ = PowerSeries.order ((PowerSeries.X ^ f.order.toNat * f.divXPowOrder).subst g) := by
      rw [PowerSeries.X_pow_order_mul_divXPowOrder]
    _ = _ := by
      rw [PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
        PowerSeries.order_mul, PowerSeries.order_pow, hunit]
      exact _root_.add_zero (f.order.toNat • g.order)

private lemma order_subst_right_linear [IsDomain R] (f : PowerSeries R) {g : PowerSeries R}
    (hg : g.constantCoeff = 0) (ho : g.order = 1) : PowerSeries.order (f.subst g) = f.order := by
  by_cases h : f = 0
  · rw [h, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
      map_zero]
  · rw [order_subst_of_ne_zero h hg, ho, nsmul_one, PowerSeries.coe_toNat_order h]

/-- Over an integral domain, an invertible change of coordinate preserves the order of every
multiplication series. -/
public lemma LawIso.nSeries_order_eq [IsDomain R] {F G : FormalGroup R}
    (u : LawIso F G) (n : ℕ) : (F.nSeries n).order = (G.nSeries n).order := by
  have hlinear : u.series.coeff 1 ≠ 0 := u.isUnit_coeff_one.ne_zero
  have hnz : u.series ≠ 0 := fun h => hlinear (by simp [h])
  have horder : u.series.order = (↑(1 : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.mpr ⟨hlinear, fun i hi => by
      have iz : i = 0 := by omega
      subst i
      rw [PowerSeries.coeff_zero_eq_constantCoeff, u.constantCoeff_series]⟩
  have h0 : (F.nSeries n).constantCoeff = 0 := (F.hasSubst_nSeries n).eq_zero
  calc
    _ = PowerSeries.order (u.series.subst (F.nSeries n)) := by
      rw [order_subst_of_ne_zero hnz h0, horder, ENat.toNat_natCast, one_nsmul]
    _ = PowerSeries.order ((G.nSeries n).subst u.series) :=
      congrArg PowerSeries.order (u.toLawHom.nSeries_comm n)
    _ = _ := order_subst_right_linear _ u.constantCoeff_series horder

/-- Over a field, the height does not depend on the chosen formal coordinate. -/
public lemma LawIso.height_eq {K : Type*} [Field K] {F G : FormalGroup K}
    (u : LawIso F G) (p : ℕ) : F.height p = G.height p := by
  classical
  have horder := u.nSeries_order_eq p
  have hz : F.nSeries p = 0 ↔ G.nSeries p = 0 := by
    rw [← PowerSeries.order_eq_top, ← PowerSeries.order_eq_top, horder]
  unfold height
  by_cases h : F.nSeries p = 0
  · simp [h, hz.mp h]
  · have hg : G.nSeries p ≠ 0 := fun q => h (hz.mpr q)
    rw [ite_eq_right h, ite_eq_right hg, horder]

open MvPowerSeries in
private lemma law_remainder_order (F : FormalGroup R) :
    (2 : ℕ∞) ≤ (F.toPowerSeries - (X 0 + X 1)).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [map_sub]
  apply sub_eq_zero.mpr
  have hdeg : d.degree = d 0 + d 1 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have small : d 0 + d 1 < 2 := hdeg ▸ hd
  rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
  · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
    · have dz : d = 0 := by
        ext i
        fin_cases i <;> assumption
      subst d
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, F.zero_constantCoeff]
    · have d1 : d = Finsupp.single 1 1 := by
        ext i
        fin_cases i
        · simpa using h0
        · have : d 1 = 1 := by omega
          simpa using this
      subst d
      simp [F.lin_coeff_Y, coeff_index_single_X]
  · have d0 : d = Finsupp.single 0 1 := by
      ext i
      fin_cases i
      · have : d 0 = 1 := by omega
        simpa using this
      · have : d 1 = 0 := by omega
        simpa using this
    subst d
    simp [F.lin_coeff_X, coeff_index_single_X]

open MvPowerSeries in
private lemma add_remainder_order (F : FormalGroup R) {σ : Type*}
    {a b : MvPowerSeries σ R} (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b)
    {k : ℕ∞} (hak : k ≤ a.order) (hbk : k ≤ b.order) :
    k * 2 ≤ (F.toPowerSeries.subst ![a, b] - (a + b)).order := by
  have hs := hasSubst_pair ha hb
  have hi : k ≤ ⨅ i : Fin 2, ((![a, b] : Fin 2 → MvPowerSeries σ R) i).order := by
    apply le_iInf
    intro i
    fin_cases i
    · exact hak
    · exact hbk
  refine (mul_le_mul' hi (law_remainder_order F)).trans ?_
  have h := MvPowerSeries.le_order_subst hs (F.toPowerSeries - (X 0 + X 1))
  rw [MvPowerSeries.subst_sub hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs] at h
  exact h

private lemma nSeries_linear [IsDomain R] (F : FormalGroup R) (n : ℕ) :
    (F.nSeries n).coeff 1 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [nSeries_succ]
      have h0 : (F.nSeries n).constantCoeff = 0 := (F.hasSubst_nSeries n).eq_zero
      have ht := (PowerSeries.one_le_order_iff_constCoeff_eq_zero).2 h0
      have h := add_remainder_order F (F.hasSubst_nSeries n) PowerSeries.HasSubst.X'
        (k := 1) (by rwa [← PowerSeries.order_eq_order])
        (by rw [← PowerSeries.order_eq_order, PowerSeries.order_X])
      have hlt : ((Finsupp.single () (1 : ℕ)).degree : ℕ∞) <
          (F.toPowerSeries.subst ![F.nSeries n, PowerSeries.X] -
            (F.nSeries n + PowerSeries.X)).order := by
        rw [Finsupp.degree_single]
        exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 1 * 2) h
      have he := MvPowerSeries.coeff_eq_of_lt_order_sub (d := Finsupp.single () 1)
        (f := F.toPowerSeries.subst ![F.nSeries n, PowerSeries.X])
        (g := F.nSeries n + PowerSeries.X) hlt
      change PowerSeries.coeff 1 _ = PowerSeries.coeff 1 (F.nSeries n + PowerSeries.X) at he
      rw [he, map_add, PowerSeries.coeff_one_X, ih, Nat.cast_succ]

open MvPowerSeries in
private lemma nSeries_endomorphism (F : FormalGroup R) [F.IsComm] (n : ℕ) :
    PowerSeries.subst F.toPowerSeries (F.nSeries n) = F.toPowerSeries.subst
      ![PowerSeries.subst (X 0) (F.nSeries n), PowerSeries.subst (X 1) (F.nSeries n)] := by
  let x : F.Point (Fin 2) := ⟨X 0, PowerSeries.HasSubst.X 0⟩
  let y : F.Point (Fin 2) := ⟨X 1, PowerSeries.HasSubst.X 1⟩
  have hxy : (x + y).val = F.toPowerSeries := by
    change F.toPowerSeries.subst ![X 0, X 1] = F.toPowerSeries
    calc
      F.toPowerSeries.subst ![X 0, X 1] = F.toPowerSeries.subst X := by
        congr 1
        funext i
        fin_cases i <;> rfl
      _ = F.toPowerSeries := by
        rw [← MvPowerSeries.map_algebraMap_eq_subst_X, Algebra.algebraMap_self,
          MvPowerSeries.map_id, RingHom.id_apply]
  calc
    _ = (n • (x + y) : F.Point (Fin 2)).val := by
      rw [← hxy, nSeries_apply]
    _ = (n • x + n • y : F.Point (Fin 2)).val := by rw [nsmul_add]
    _ = _ := by
      rw [add_apply, ← nSeries_apply F x, ← nSeries_apply F y]

open MvPowerSeries in
private lemma coeff_subst_leading {σ : Type*} (f : PowerSeries R)
    {g : MvPowerSeries σ R} (hg : g.constantCoeff = 0) {d : σ →₀ ℕ}
    (hd : d.degree ≤ f.order.toNat) :
    coeff d (PowerSeries.subst g f) =
      coeff d (C (f.coeff f.order.toNat) * g ^ f.order.toNat) := by
  let m := f.order.toNat
  let a := f.coeff m
  let lead : PowerSeries R := PowerSeries.C a * PowerSeries.X ^ m
  have hr : (↑(m + 1) : ℕ∞) ≤ (f - lead).order := by
    apply PowerSeries.nat_le_order
    intro j hj
    change PowerSeries.coeff j (f - PowerSeries.C a * PowerSeries.X ^ m) = 0
    rw [map_sub, PowerSeries.coeff_C_mul_X_pow]
    by_cases e : j = m
    · subst j
      rw [ite_eq_left rfl, sub_self]
    · rw [ite_eq_right e, sub_zero]
      exact PowerSeries.coeff_of_lt_order_toNat _ (by omega)
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hg
  have h := hr.trans (PowerSeries.le_order_subst_left (φ := f - lead) hg)
  rw [PowerSeries.subst_sub hs] at h
  have hl : PowerSeries.subst g lead = C a * g ^ m := by
    unfold lead
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_C, PowerSeries.subst_pow hs,
      PowerSeries.subst_X hs]
  rw [hl] at h
  apply MvPowerSeries.coeff_eq_of_lt_order_sub
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hd)).trans_le h

open MvPowerSeries in
private lemma pow_approximation {σ : Type*} {a b : MvPowerSeries σ R}
    (ha : 1 ≤ a.order) (hb : 1 ≤ b.order) (h : 2 ≤ (a - b).order)
    {m : ℕ} (hm : 0 < m) : (↑(m + 1) : ℕ∞) ≤ (a ^ m - b ^ m).order := by
  have bound := MvPowerSeries.add_nsmul_le_order_prod_sub_prod
    (s := (Finset.univ : Finset (Fin m))) (a := fun _ => a) (b := fun _ => b)
    (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => h)
  have index : (2 : ℕ∞) + (m - 1) • (1 : ℕ∞) = (↑(m + 1) : ℕ∞) := by
    rw [nsmul_one]
    exact_mod_cast (show 2 + (m - 1) = m + 1 by omega)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, index] using bound

open MvPowerSeries in
private lemma coeff_leading_endomorphism (F : FormalGroup R) [F.IsComm] (n : ℕ)
    (f : PowerSeries R) (hf : f = F.nSeries n) (m : ℕ) (hm : m = f.order.toNat)
    (hmpos : 0 < m) (horder : (m : ℕ∞) ≤ f.order) (d : Fin 2 →₀ ℕ) (hd : d.degree = m) :
    coeff d (C (f.coeff m) * (X 0 + X 1) ^ m) =
      coeff d (C (f.coeff m) * X 0 ^ m) + coeff d (C (f.coeff m) * X 1 ^ m) := by
  let c := f.coeff m
  let F₀ := F.toPowerSeries
  let L : MvPowerSeries (Fin 2) R := X 0 + X 1
  let U : MvPowerSeries (Fin 2) R := PowerSeries.subst (X 0) f
  let V : MvPowerSeries (Fin 2) R := PowerSeries.subst (X 1) f
  have hF : F₀.constantCoeff = 0 := F.zero_constantCoeff
  have hL : L.constantCoeff = 0 := by simp [L]
  have hFL : (↑(m + 1) : ℕ∞) ≤ (F₀ ^ m - L ^ m).order :=
    pow_approximation (one_le_order_iff_constCoeff_eq_zero.mpr hF)
      (one_le_order_iff_constCoeff_eq_zero.mpr hL) (law_remainder_order F) hmpos
  have hcFL : (↑(m + 1) : ℕ∞) ≤ (C c * F₀ ^ m - C c * L ^ m).order := by
    rw [← mul_sub]
    calc
      _ ≤ (F₀ ^ m - L ^ m).order := hFL
      _ ≤ (C c : MvPowerSeries (Fin 2) R).order + (F₀ ^ m - L ^ m).order :=
        le_add_of_nonneg_left (zero_le : 0 ≤ (C c : MvPowerSeries (Fin 2) R).order)
      _ ≤ _ := le_order_mul ..
  have lt_m : (d.degree : ℕ∞) < (↑(m + 1) : ℕ∞) := by
    exact_mod_cast (by omega : d.degree < m + 1)
  have eqFL : coeff d (C c * F₀ ^ m) = coeff d (C c * L ^ m) :=
    coeff_eq_of_lt_order_sub (lt_m.trans_le hcFL)
  have hsub : PowerSeries.HasSubst f := by
    rw [hf]
    exact F.hasSubst_nSeries n
  have hu : PowerSeries.HasSubst U :=
    MvPowerSeries.IsNilpotent_subst (PowerSeries.HasSubst.X 0).const hsub
  have hv : PowerSeries.HasSubst V :=
    MvPowerSeries.IsNilpotent_subst (PowerSeries.HasSubst.X 1).const hsub
  have huo : (m : ℕ∞) ≤ U.order := horder.trans
    (PowerSeries.le_order_subst_left (constantCoeff_X _))
  have hvo : (m : ℕ∞) ≤ V.order := horder.trans
    (PowerSeries.le_order_subst_left (constantCoeff_X _))
  have hUV : (m : ℕ∞) * 2 ≤ (F₀.subst ![U, V] - (U + V)).order :=
    add_remainder_order F hu hv huo hvo
  have ltUV : (d.degree : ℕ∞) < (F₀.subst ![U, V] - (U + V)).order :=
    (lt_of_lt_of_le lt_m (by exact_mod_cast (by omega : m + 1 ≤ m * 2))).trans_le hUV
  have eqUV : coeff d (F₀.subst ![U, V]) = coeff d (U + V) := coeff_eq_of_lt_order_sub ltUV
  have d_le : d.degree ≤ f.order.toNat := by omega
  change coeff d (C c * L ^ m) = _
  calc
    _ = coeff d (C c * F₀ ^ m) := eqFL.symm
    _ = coeff d (PowerSeries.subst F₀ f) := by
      simpa only [← hm, c] using (coeff_subst_leading f hF d_le).symm
    _ = coeff d (F₀.subst ![U, V]) := by
      change coeff d (PowerSeries.subst F.toPowerSeries f) =
        coeff d (F.toPowerSeries.subst ![PowerSeries.subst (X 0) f, PowerSeries.subst (X 1) f])
      rw [hf, nSeries_endomorphism]
    _ = coeff d U + coeff d V := by rw [eqUV, map_add]
    _ = _ := by
      rw [coeff_subst_leading f (constantCoeff_X 0) d_le,
        coeff_subst_leading f (constantCoeff_X 1) d_le, ← hm]

open MvPowerSeries in
private lemma coeff_binomial_bivariate (m i : ℕ) (hi : i ≤ m) :
    coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (m - i))
      (((X 0 + X 1) : MvPowerSeries (Fin 2) R) ^ m) = (m.choose i : R) := by
  let d (j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (m - j)
  have atZero (j : ℕ) : d j 0 = j := by simp [d]
  have term (j : ℕ) : (X 0 : MvPowerSeries (Fin 2) R) ^ j * X 1 ^ (m - j) *
      (m.choose j : MvPowerSeries (Fin 2) R) = monomial (d j) (m.choose j : R) := by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
    rw [← map_natCast (C (σ := Fin 2) (R := R)), ← monomial_zero_eq_C_apply,
      monomial_mul_monomial, _root_.add_zero, one_mul]
  change coeff (d i) _ = _
  rw [add_pow, map_sum, Finset.sum_eq_single i]
  · rw [term, coeff_monomial_same]
  · intro j _ hj
    rw [term, coeff_monomial_ne]
    intro h
    apply hj
    simpa only [atZero] using congrArg (fun k : Fin 2 →₀ ℕ => k 0) h.symm
  · simp [Finset.mem_range, Nat.lt_succ_of_le hi]

open MvPowerSeries in
private lemma intermediate_choose_zero {K : Type*} [Field K] (F : FormalGroup K) [F.IsComm]
    (n : ℕ) (hf : F.nSeries n ≠ 0) (i : ℕ) (hi : 0 < i)
    (him : i < (F.nSeries n).order.toNat) :
    (((F.nSeries n).order.toNat).choose i : K) = 0 := by
  let f := F.nSeries n
  let m := f.order.toNat
  let a := f.coeff m
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (m - i)
  have di : d 0 = i := by simp [d]
  have dj : d 1 = m - i := by simp [d]
  have dd : d.degree = m := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, di, dj, Nat.add_sub_of_le him.le]
  have i_lt_m : i < m := him
  have d0 : d ≠ Finsupp.single 0 m := by
    intro h
    have hd := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    have hz : Finsupp.single (0 : Fin 2) m 1 = 0 := by simp
    rw [dj, hz] at hd
    omega
  have d1 : d ≠ Finsupp.single 1 m := by
    intro h
    have hd := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have hz : Finsupp.single (1 : Fin 2) m 0 = 0 := by simp
    rw [di, hz] at hd
    omega
  have he := coeff_leading_endomorphism F n f rfl m rfl (hi.trans him)
    (PowerSeries.coe_toNat_order hf).le d dd
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_binomial_bivariate m i him.le,
    coeff_X_pow, coeff_X_pow, ite_eq_right d0, ite_eq_right d1] at he
  simp only [mul_zero, _root_.add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (PowerSeries.coeff_order hf)

/-- For a commutative formal group law over a field of prime characteristic `p`, a nonzero
`p`-series has order `p^h` for some positive integer `h`. -/
public lemma exists_pos_order_nSeries_eq_pow {K : Type*} [Field K] (F : FormalGroup K)
    [F.IsComm] (p : ℕ) [Fact p.Prime] [CharP K p] (hf : F.nSeries p ≠ 0) :
    ∃ h : ℕ, 0 < h ∧ (F.nSeries p).order = (↑(p ^ h) : ℕ∞) := by
  let f := F.nSeries p
  let m := f.order.toNat
  have hnz : f.coeff m ≠ 0 := PowerSeries.coeff_order hf
  have hm : 1 < m := by
    by_contra h
    have cases_m : m = 0 ∨ m = 1 := by omega
    rcases cases_m with h0 | h1
    · apply hnz
      rw [h0, PowerSeries.coeff_zero_eq_constantCoeff]
      exact (F.hasSubst_nSeries p).eq_zero
    · apply hnz
      rw [h1, nSeries_linear, CharP.cast_eq_zero K p]
  have hpow : m = p ^ multiplicity p m := by
    apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (by omega)
    intro i hi
    have hlo : 0 < i := (Finset.mem_Icc.mp hi).1
    have hup : i < m := by have := (Finset.mem_Icc.mp hi).2; omega
    apply Nat.modEq_zero_iff_dvd.mpr
    exact (CharP.cast_eq_zero_iff K p (m.choose i)).mp
      (intermediate_choose_zero F p hf i hlo hup)
  refine ⟨multiplicity p m, ?_, ?_⟩
  · by_contra h
    have hz : multiplicity p m = 0 := by omega
    rw [hz, pow_zero] at hpow
    omega
  · rw [← hpow]
    exact (PowerSeries.coe_toNat_order hf).symm

/-- The height of a one-dimensional commutative formal group law over a field of prime
characteristic is infinite exactly when its `p`-series vanishes. Otherwise it is the positive
integer `h` for which the first nonzero term has degree `p^h`. An isomorphism of laws preserves
this height. -/
public lemma height_spec {K : Type*} [Field K] (F : FormalGroup K) [F.IsComm]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    (F.height p = ⊤ ↔ F.nSeries p = 0) ∧
      (F.nSeries p ≠ 0 → ∃ h : ℕ, 0 < h ∧ F.height p = h ∧
        (F.nSeries p).order = (↑(p ^ h) : ℕ∞)) ∧
      (∀ {G : FormalGroup K}, LawIso F G → F.height p = G.height p) := by
  refine ⟨F.height_eq_top_iff p, ?_, fun u => u.height_eq p⟩
  intro hf
  obtain ⟨h, hh, ho⟩ := F.exists_pos_order_nSeries_eq_pow p hf
  exact ⟨h, hh, F.height_eq_of_order_eq_pow (Fact.out : p.Prime).one_lt ho, ho⟩

/-- The additive formal group has infinite height in characteristic `p`. -/
public lemma height_additive (p : ℕ) [CharP R p] : (𝔾ₐ (R := R)).height p = ⊤ := by
  apply (height_eq_top_iff _ _).2
  let _ : CharP (PowerSeries R) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) p
  rw [nSeries_additive, nsmul_eq_mul, CharP.cast_eq_zero (PowerSeries R) p, zero_mul]

/-- In prime characteristic `p`, the multiplication-by-`p` series of the multiplicative law is
`X^p`. -/
public lemma nSeries_multiplicative_char (p : ℕ) [Fact p.Prime] [CharP R p] :
    (𝔾ₘ (R := R)).nSeries p = (PowerSeries.X : PowerSeries R) ^ p := by
  let _ : CharP (PowerSeries R) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) p
  rw [nSeries_multiplicative, add_pow_char (1 : PowerSeries R) PowerSeries.X p, one_pow]
  exact add_sub_cancel_left 1 _

/-- The multiplicative formal group has height one in prime characteristic `p`. -/
public lemma height_multiplicative (p : ℕ) [Fact p.Prime] [CharP R p] :
    (𝔾ₘ (R := R)).height p = 1 := by
  have hp : p.Prime := Fact.out
  let _ : Nontrivial R := CharP.nontrivial_of_char_ne_one hp.ne_one
  apply height_eq_of_order_eq_pow _ hp.one_lt
  rw [nSeries_multiplicative_char, PowerSeries.order_X_pow, pow_one]


/-- Height is infinite for the zero `p`-series; finite height `n ≥ 1` means that
its least nonzero exponent is `p ^ n`. -/
@[expose] public def HasHeight {k : Type*} [CommRing k] (F : FormalGroup k) (p : ℕ) (h : ℕ∞) :
    Prop :=
  (h = ⊤ ∧ nSeries F p = 0) ∨
    ∃ n : ℕ, 1 ≤ n ∧ h = (n : ℕ∞) ∧
      PowerSeries.order (nSeries F p) = ((p ^ n : ℕ) : ℕ∞)

private lemma hasHeight_iff_of_order_eq {k : Type*} [CommRing k] {F G : FormalGroup k} {p : ℕ}
    (ho : PowerSeries.order (nSeries F p) = PowerSeries.order (nSeries G p)) (h : ℕ∞) :
    HasHeight F p h ↔ HasHeight G p h := by
  have hz : nSeries F p = 0 ↔ nSeries G p = 0 := by
    rw [← PowerSeries.order_eq_top, ← PowerSeries.order_eq_top, ho]
  unfold HasHeight
  rw [hz, ho]

/-- A one-dimensional commutative formal group law over a field of positive
characteristic `p` has a unique height. If its `p`-series is nonzero, its first
nonzero term has degree `p ^ h` for a positive integer `h`; the zero series has
infinite height. A formal change of coordinate preserves the first exponent
and hence the height. Here `nSeries F p` is the formal sum of `p` copies of `T`,
and `PowerSeries.order` is its least nonzero exponent, or infinity for zero.

Sources: N. P. Strickland, *Formal Schemes and Formal Groups*, §7.1, “Heights”,
https://arxiv.org/abs/math/0011121; D. C. Ravenel, *Complex Cobordism and Stable
Homotopy Groups of Spheres*, Appendix 2, §§2–3,
https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf. -/
public theorem existsUnique_height
    (k : Type*) [Field k] (p : ℕ) (hp : 0 < p) [CharP k p]
    (F : FormalGroup k) [F.IsComm] :
    (∃! h : ℕ∞, HasHeight F p h) ∧
      ∀ (G : FormalGroup k) [G.IsComm] (_ : FormalGroup.LawIso F G),
        PowerSeries.order (nSeries F p) = PowerSeries.order (nSeries G p) ∧
          ∀ h : ℕ∞, HasHeight F p h ↔ HasHeight G p h := by
  have hprime : p.Prime := CharP.char_prime_of_ne_zero k hp.ne'
  have : Fact p.Prime := ⟨hprime⟩
  refine ⟨?_, fun G _ u => ⟨u.nSeries_order_eq p, hasHeight_iff_of_order_eq (u.nSeries_order_eq p)⟩⟩
  by_cases hz : nSeries F p = 0
  · refine ⟨⊤, Or.inl ⟨rfl, hz⟩, fun h hh => ?_⟩
    rcases hh with ⟨rfl, _⟩ | ⟨n, -, -, ho⟩
    · rfl
    · rw [hz, PowerSeries.order_zero] at ho
      exact absurd ho.symm (ENat.natCast_ne_top _)
  · obtain ⟨n, hn, -, ho⟩ := (F.height_spec p).2.1 hz
    refine ⟨n, Or.inr ⟨n, hn, rfl, ho⟩, fun h hh => ?_⟩
    rcases hh with ⟨-, h0⟩ | ⟨m, -, rfl, hm⟩
    · exact absurd h0 hz
    · rw [ho, Nat.cast_inj] at hm
      rw [Nat.pow_right_injective hprime.two_le hm]

end FormalGroup
