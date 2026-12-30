/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Complementary lines in the sheared Gaussian torus

Geometric reading (not formalized here): in the complex torus $T_w=\mathbf C^2/L_w$, the line
$(\lambda z,z)$ has period lattice $P(\lambda)$, so for $\lambda\in\mathbf Q(i)$ it gives an
elliptic subgroup whose projection to $\mathbf C/\mathbf Z[i]$ is an isogeny of degree
$D(\lambda)$. The main theorem gives the least such degree, $q$, and counts the slopes
attaining it modulo the shears $\lambda\mapsto\lambda+g$, $g\in\mathbf Z[i]$.
-/
namespace GaussianTorusComplements
open Finset
private abbrev Pair :=
  ℤ × ℤ

private def gaussian (z : ℂ) : Prop :=
  ∃ a b : ℤ, z.re = a ∧ z.im = b

private noncomputable def liftZ (c : Pair) : ℂ :=
  c.1 + c.2 * Complex.I

private noncomputable def shear (r s : ℤ) (q : ℕ) : ℂ :=
  liftZ (r, s) / q

private noncomputable def offset (w slope : ℂ) (c : Pair) : ℂ :=
  slope * liftZ c - c.2 * w

private lemma reIm (w slope : ℂ) (c d : ℤ) :
    (offset w slope (c, d)).re = slope.re * c - slope.im * d - d * w.re ∧
      (offset w slope (c, d)).im = slope.re * d + slope.im * c - d * w.im :=
  by simp [offset, liftZ, Complex.mul_re, Complex.mul_im]

private lemma primAdd {z w : ℂ} (h : gaussian z) (g : gaussian w) : gaussian (z + w) := by
  obtain ⟨a, b, e, f⟩ := h; obtain ⟨c, d, g, h⟩ := g
  exact ⟨a + c, b + d, by simp [e, g], by simp [f, h]⟩

private lemma primNeg {z : ℂ} (h : gaussian z) : gaussian (-z) := by
  obtain ⟨a, b, e, f⟩ := h; exact ⟨-a, -b, by simp [e], by simp [f]⟩

private noncomputable def periods (w slope : ℂ) : AddSubgroup Pair
    where
  carrier := {c | gaussian (offset w slope c)}
  zero_mem' := by exact ⟨0, 0, by simp [offset, liftZ], by simp [offset, liftZ]⟩
  add_mem' := by
    intro a b ha hb; change gaussian _
    rw [show offset w slope (a + b) = offset w slope a + offset w slope b by
        simp [offset, liftZ]; ring]
    exact primAdd ha hb
  neg_mem' := by
    intro a ha; change gaussian _
    rw [show offset w slope (-a) = -offset w slope a by
    simp [offset, liftZ]; ring]
    exact primNeg ha

private lemma multPeriods (w slope : ℂ) (a : Pair) :
    let H := periods w slope
    H.index • a ∈ H := by
  intro H; apply (QuotientAddGroup.eq_zero_iff ..).mp; rw [QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

private lemma arr (r s : ℤ) {q : ℕ} :
    (shear r s q).re = (r : ℝ) / q ∧ (shear r s q).im = (s : ℝ) / q := by
  simp [shear, liftZ, Complex.div_natCast_re, Complex.div_natCast_im]

private lemma denominator {q D : ℕ} {r s : ℤ} (pr : (Int.gcd r s).Coprime q)
    (dr : (q : ℤ) ∣ (D : ℤ) * r) (ds : (q : ℤ) ∣ (D : ℤ) * s) : q ∣ D := by
  have c : IsCoprime (q : ℤ) (Int.gcd r s : ℤ) := pr.symm.isCoprime
  have bez := Int.gcd_eq_gcd_ab r s
  apply Int.natCast_dvd_natCast.mp; apply c.dvd_of_dvd_mul_right; rw [bez]
  convert dvd_add (dr.mul_right (Int.gcdA r s)) (ds.mul_right (Int.gcdB r s)) using 1
  ring

private lemma force {q : ℕ} (hq : 0 < q) (r s : ℤ) (pr : (Int.gcd r s).Coprime q)
    (slope : ℂ) :
    let H := periods (shear r s q) slope
    let D := H.index
    q ∣ D ∧ ∃ x y : ℤ, (D : ℝ) * slope.re = x ∧ (D : ℝ) * slope.im = y := by
  intro H D; have u := multPeriods (shear r s q) slope (1, 0)
  have v := multPeriods (shear r s q) slope (0, 1)
  change D • ((1, 0) : Pair) ∈ H at u; change D • ((0, 1) : Pair) ∈ H at v
  rw [show D • ((1, 0) : Pair) = ((D : ℤ), 0) by
  ext <;> simp] at u
  rw [show D • ((0, 1) : Pair) = (0, (D : ℤ)) by ext <;> simp] at v
  obtain ⟨x, y, hx, hy⟩ := u; obtain ⟨a, b, ha, hb⟩ := v; obtain ⟨vr, vi⟩ := arr r s (q := q)
  rw [(reIm ..).1] at hx ha; rw [(reIm ..).2] at hy hb
  simp only [Int.cast_natCast, Int.cast_zero, mul_zero, zero_mul, sub_zero, add_zero,
    zero_sub, zero_add, vr, vi] at hx hy ha hb
  refine ⟨denominator pr ?_ ?_, x, y, by linarith, by linarith⟩
  · refine ⟨-y - a, ?_⟩; have nz : (q : ℝ) ≠ 0 := by positivity
    field_simp [nz] at ha; apply (Int.cast_injective (α := ℝ)); push_cast
    linear_combination -ha - q * hy
  · refine ⟨x - b, ?_⟩; have nz : (q : ℝ) ≠ 0 := by positivity
    field_simp [nz] at hb; apply (Int.cast_injective (α := ℝ)); push_cast
    linear_combination -hb + q * hx

private def multiples (M : ℕ) : AddSubgroup Pair :=
  (Int.castAddHom (ZMod M)).prodMap (Int.castAddHom (ZMod M)) |>.ker

private lemma multiIndex (M : ℕ) : (multiples M).index = M ^ 2 := by
  let f : Pair →+ ZMod M × ZMod M :=
    (Int.castAddHom (ZMod M)).prodMap (Int.castAddHom (ZMod M))
  have onto : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨a, e⟩ := ZMod.intCast_surjective x
    obtain ⟨b, h⟩ := ZMod.intCast_surjective y; exact ⟨(a, b), Prod.ext e h⟩
  change f.ker.index = _
  rw [AddSubgroup.index_ker, f.range_eq_top.mpr onto,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_prod, Nat.card_zmod, pow_two]

private lemma containsMultiples {M : ℕ} {H : AddSubgroup Pair} (gx : ((M : ℤ), 0) ∈ H)
    (gy : (0, (M : ℤ)) ∈ H) : multiples M ≤ H := by
  rintro ⟨a, b⟩ h
  change ((a : ZMod M), (b : ZMod M)) = 0 at h; have e := Prod.mk.inj h
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a M).mp e.1
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b M).mp e.2; rw [hx, hy]
  convert H.add_mem (H.zsmul_mem gx x) (H.zsmul_mem gy y) using 1; ext <;> simp [mul_comm]

private lemma criterion {q : ℕ} (hq : 0 < q) (r s : ℤ) (pr : (Int.gcd r s).Coprime q)
    (slope : ℂ) :
    (periods (shear r s q) slope).index ≠ 0 ↔ ∃ x y : ℚ, slope.re = x ∧ slope.im = y := by
  let H := periods (shear r s q) slope; change H.index ≠ 0 ↔ _; constructor
  · intro nz; obtain ⟨_, x, y, hx, hy⟩ := force hq r s pr slope
    refine ⟨(x : ℚ) / H.index, (y : ℚ) / H.index, ?_, ?_⟩ <;> push_cast <;>
        apply (eq_div_iff (by exact_mod_cast nz)).mpr <;>
      linarith
  · rintro ⟨x, y, hx, hy⟩; let M := q * x.den * y.den
    have mx : 0 < M := Nat.mul_pos (Nat.mul_pos hq x.pos) y.pos; have hz := arr r s (q := q)
    have xn : (x : ℝ) * x.den = x.num := by
      exact_mod_cast
        (by rw [← eq_div_iff (by exact_mod_cast x.den_ne_zero), Rat.num_div_den] :
          x * (x.den : ℚ) = x.num)
    have yn : (y : ℝ) * y.den = y.num := by
      exact_mod_cast
        (by rw [← eq_div_iff (by exact_mod_cast y.den_ne_zero), Rat.num_div_den] :
          y * (y.den : ℚ) = y.num)
    have gx : ((M : ℤ), 0) ∈ H := by
      refine ⟨q * y.den * x.num, q * x.den * y.num, ?_, ?_⟩ <;>
        first
        | rw [(reIm ..).1]
        | rw [(reIm ..).2]
      all_goals
        dsimp only [M]; push_cast
        simp only [hx, hy, zero_mul, mul_zero, sub_zero, zero_add]
      · linear_combination q * y.den * xn
      · linear_combination q * x.den * yn
    have gy : (0, (M : ℤ)) ∈ H := by
      refine
        ⟨-(q * x.den * y.num) - x.den * y.den * r, q * y.den * x.num - x.den * y.den * s,
          ?_, ?_⟩
      · rw [(reIm ..).1, hx, hy, hz.1]; dsimp only [M]; push_cast; field_simp
        linear_combination -(q : ℝ) * x.den * yn
      · rw [(reIm ..).2, hx, hy, hz.2]; dsimp only [M]; push_cast; field_simp
        linear_combination (q : ℝ) * y.den * xn
    have d := AddSubgroup.index_dvd_of_le (containsMultiples gx gy); rw [multiIndex] at d
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ mx.ne') d

private lemma pivot {q : ℕ} (hq : 0 < q) (a b c d : ℤ)
    (unim :
      ∀ p : ℕ,
        p.Prime → p ∣ q → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    ∃ t u v : ZMod q, u * ((a : ZMod q) + b * t) + v * ((c : ZMod q) + d * t) = 1 := by
  classical
  let f (p : ℕ) : ℕ := if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then 1 else 0
  let crt :=
    Nat.chineseRemainderOfFinset f id q.primeFactors
      (fun p h => (Nat.prime_of_mem_primeFactors h).ne_zero)
      (by
        intro p hp s hs ne
        exact
          (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
            (fun x =>
              ne
                ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
                      (Nat.prime_of_mem_primeFactors hs)).mp
                  x)))
  let t : ℤ := crt.val; let A := a + b * t; let C := c + d * t; let G := Int.gcd A C
  have cop : G.Coprime q := by
    apply Nat.coprime_of_dvd; intro p pp pg pq
    have h : ((p : ℕ) : ℤ) ∣ A :=
      ((Int.natCast_dvd_natCast.mpr pg).trans (Int.gcd_dvd_left ..))
    have j : ((p : ℕ) : ℤ) ∣ C :=
      ((Int.natCast_dvd_natCast.mpr pg).trans (Int.gcd_dvd_right ..))
    have g := crt.property p (Nat.mem_primeFactors.mpr ⟨pp, pq, hq.ne'⟩)
    have cast : (t : ZMod p) = f p := by
      simpa only [t, Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff ..).mpr g
    have h' : (a : ZMod p) + b * (f p) = 0 := by
      rw [← cast]
      simpa only [A, Int.cast_add, Int.cast_mul] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr h
    have j' : (c : ZMod p) + d * (f p) = 0 := by
      rw [← cast]
      simpa only [C, Int.cast_add, Int.cast_mul] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mpr j
    by_cases z : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c
    · have ar := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr z.1
      have cr := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr z.2
      simp only [f, ite_eq_left z, Nat.cast_one, mul_one, ar, cr, zero_add] at h' j'
      exact
        unim p pp pq
          ⟨z.1, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h', z.2,
            (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp j'⟩
    · simp only [f, ite_eq_right z, Nat.cast_zero, mul_zero, add_zero] at h' j'
      exact
        z
          ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h',
            (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp j'⟩
  obtain ⟨l, n, bez⟩ := cop.isCoprime
  have ec : (l : ZMod q) * G = 1 := by
    have e := congrArg (fun x : ℤ => (x : ZMod q)) bez
    simpa using e
  have g := congrArg (fun x : ℤ => (x : ZMod q)) (Int.gcd_eq_gcd_ab A C); push_cast at g
  refine ⟨t, (l : ZMod q) * (A.gcdA C), (l : ZMod q) * (A.gcdB C), ?_⟩
  dsimp only [G] at ec; rw [g] at ec; dsimp only [A, C] at ec ⊢; push_cast at ec
  linear_combination ec

private abbrev Rpair (q : ℕ) :=
  ZMod q × ZMod q

private def linear (q : ℕ) (a b c d : ZMod q) : Rpair q →+ Rpair q
    where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring

private def castPair (q : ℕ) : Pair →+ Rpair q :=
  (Int.castAddHom (ZMod q)).prodMap (Int.castAddHom (ZMod q))

private lemma surjCast (q : ℕ) : Function.Surjective (castPair q) := by
  rintro ⟨x, y⟩
  obtain ⟨a, h⟩ := ZMod.intCast_surjective x; obtain ⟨b, g⟩ := ZMod.intCast_surjective y
  exact ⟨(a, b), Prod.ext h g⟩

private def rotate (q : ℕ) (A C u v : ZMod q) (bez : u * A + v * C = 1) :
    Rpair q ≃+ Rpair q where
  toFun := linear q u v (-C) A
  invFun := linear q A (-v) C u
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> dsimp [linear] <;>
      first
      | linear_combination x * bez
      | linear_combination y * bez
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> dsimp [linear] <;>
      first
      | linear_combination x * bez
      | linear_combination y * bez
  map_add' := map_add _

private lemma linCard {q : ℕ} (a b c d t u v : ZMod q)
    (bez : u * (a + b * t) + v * (c + d * t) = 1) :
    Nat.card (linear q a b c d).range = q * addOrderOf (a * d - b * c) := by
  let A := a + b * t; let C := c + d * t; let E := rotate q A C u v bez
  let det := a * d - b * c; let f := linear q a b c d; let g := E.toAddMonoidHom.comp f
  have val (x y : ZMod q) :
    g (x, y) = ((u * a + v * c) * x + (u * b + v * d) * y, det * (y - t * x)) := by
    change
      (u * (a * x + b * y) + v * (c * x + d * y),
          -C * (a * x + b * y) + A * (c * x + d * y)) =
        _
    apply Prod.ext <;> dsimp [A, C, det] <;> ring
  let S := AddSubgroup.zmultiples det
  have full : g.range = (⊤ : AddSubgroup (ZMod q)).prod S := by
    ext z; constructor
    · rintro ⟨⟨x, y⟩, rfl⟩; rw [val]; refine ⟨AddSubgroup.mem_top _, ?_⟩
      obtain ⟨k, h⟩ := ZMod.intCast_surjective (y - t * x)
      exact ⟨k, by simp [zsmul_eq_mul, h, mul_comm]⟩
    · rintro ⟨_, ⟨k, h⟩⟩; let y' : ZMod q := k; let x := z.1 - (u * b + v * d) * y'
      refine ⟨(x, t * x + y'), ?_⟩; rw [val]; apply Prod.ext
      · dsimp only; dsimp [x]; linear_combination (z.1 - (u * b + v * d) * y') * bez
      · dsimp only; rw [add_sub_cancel_left]; rw [← h]; simp [y', zsmul_eq_mul, mul_comm]
  have mapEq : g.range = f.range.map E.toAddMonoidHom := by
    ext x
    constructor <;> simp [g, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have e := AddSubgroup.equivMapOfInjective f.range E.toAddMonoidHom E.injective
  rw [Nat.card_congr e.toEquiv, ← mapEq, full,
    Nat.card_congr (AddSubgroup.prodEquiv ..).toEquiv, Nat.card_prod,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod, Nat.card_zmultiples]

private def poly {R : Type*} [CommRing R] (r s x y : R) : R :=
  x ^ 2 + y ^ 2 - s * x + r * y

private lemma primMod {p q : ℕ} (hp : p.Prime) (pq : p ∣ q) {r s : ℤ}
    (pr : (Int.gcd r s).Coprime q) (dr : (p : ℤ) ∣ r) (ds : (p : ℤ) ∣ s) : False := by
  have g : p ∣ Int.gcd r s :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp dr) (Int.ofNat_dvd_left.mp ds)
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt g pq) pr

private lemma integ {q : ℕ} (hq : 0 < q) (d : ℤ) :
    (∃ k : ℤ, (d : ℝ) / q = k) ↔ (q : ℤ) ∣ d := by
  constructor
  · rintro ⟨k, e⟩; refine ⟨k, ?_⟩; apply Int.cast_injective (α := ℝ); push_cast
    rw [div_eq_iff (by positivity)] at e; linarith
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; field_simp⟩

private lemma deg {q : ℕ} (hq : 0 < q) (r s x y : ℤ) (pr : (Int.gcd r s).Coprime q) :
    (periods (shear r s q) (shear x y q)).index = q ^ 2 / (q.gcd (poly r s x y).natAbs) := by
  let a := x; let b := -(y + r); let c := y; let d := x - s; let f := linear q a b c d
  let g := f.comp (castPair q)
  have ker : periods (shear r s q) (shear x y q) = g.ker := by
    ext ⟨i, j⟩
    have e :
      (offset (shear r s q) (shear x y q) (i, j)).re = ((a * i + b * j : ℤ) : ℝ) / q ∧
        (offset (shear r s q) (shear x y q) (i, j)).im = ((c * i + d * j : ℤ) : ℝ) / q := by
      obtain ⟨a1, b1⟩ := arr r s (q := q); obtain ⟨a2, b2⟩ := arr x y (q := q)
      obtain ⟨m, n⟩ := reIm (shear r s q) (shear x y q) i j; rw [m, n, a1, b1, a2, b2]
      dsimp [a, b, c, d]; push_cast; constructor <;> ring
    change gaussian _ ↔ (((a : ZMod q) * i + b * j, (c : ZMod q) * i + d * j) = (0, 0))
    unfold gaussian
    rw [e.1, e.2, Prod.mk.injEq, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ←
      Int.cast_mul, ← Int.cast_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, ← integ hq, ← integ hq]
    aesop
  have im : g.range = f.range := by
    ext z; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨v, rfl⟩; obtain ⟨w, rfl⟩ := surjCast q v; exact ⟨w, rfl⟩
  obtain ⟨t, u, v, bez⟩ :=
    pivot hq a b c d
      (by
        intro p hp pq h; obtain ⟨ax, by', cy, dx⟩ := h; apply primMod hp pq pr
        · exact (dvd_add_right cy).mp (dvd_neg.mp by')
        · exact (dvd_sub_right ax).mp dx)
  have det : (a : ZMod q) * d - b * c = ((poly r s x y : ℤ) : ZMod q) := by
    dsimp [a, b, c, d, poly]; push_cast; ring
  have ord (z : ℤ) : addOrderOf (z : ZMod q) = q / q.gcd z.natAbs := by
    cases z with
    | ofNat n => simpa using ZMod.addOrderOf_coe n hq.ne'
    | negSucc n =>
      rw [Int.cast_negSucc, addOrderOf_neg]
      exact ZMod.addOrderOf_coe (n + 1) hq.ne'
  rw [ker, AddSubgroup.index_ker, im, linCard _ _ _ _ _ _ _ bez, det, ord, pow_two,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..)]

private lemma leastDeg {q : ℕ} (hq : 0 < q) (r s : ℤ) (pr : (Int.gcd r s).Coprime q) :
    (periods (shear r s q) 0).index = q := by
  simpa [shear, liftZ, poly, pow_two, Nat.mul_div_cancel _ hq] using deg hq r s 0 0 pr

private lemma minIff {q : ℕ} (hq : 0 < q) (r s x y : ℤ) (pr : (Int.gcd r s).Coprime q) :
    (periods (shear r s q) (shear x y q)).index = q ↔ poly (r : ZMod q) s x y = 0 := by
  have p : ((poly r s x y : ℤ) : ZMod q) = poly (r : ZMod q) s x y := by simp [poly]
  rw [deg hq r s x y pr, ← p, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left,
    pow_two, Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..)]
  let G := q.gcd (poly r s x y).natAbs; have gd : G ∣ q := Nat.gcd_dvd_left ..
  constructor
  · intro e
    have o : q / G = 1 :=
      Nat.eq_of_mul_eq_mul_left hq
        (by
          simpa only [mul_one] using
            (show q * (q / G) = q * 1 by simpa only [mul_one] using e))
    have d := Nat.div_mul_cancel gd; rw [o, one_mul] at d; exact d ▸ Nat.gcd_dvd_right q _
  · intro h; rw [Nat.gcd_eq_left h, Nat.div_self hq, mul_one]

private abbrev Sol (q : ℕ) (r s : ℤ) :=
  { z : ZMod q × ZMod q // poly (r : ZMod q) s z.1 z.2 = 0 }

private noncomputable def count (q : ℕ) (r s : ℤ) : ℕ :=
  Nat.card (Sol q r s)

private lemma crtCount {q : ℕ} (hq : 0 < q) (r s : ℤ) :
    count q r s = ∏ p ∈ q.primeFactors, count (p ^ q.factorization p) r s := by
  classical
  let E := ZMod.equivPi q hq.ne'
  let M (p : q.primeFactors) := p.val ^ q.factorization p.val
  let eq : Sol q r s ≃ (∀ p : q.primeFactors, Sol (M p) r s) :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ p =>
        ⟨((E x) p, (E y) p), by
          have z := congrArg (fun v : ZMod q => (E v) p) h
          simpa [poly] using z⟩
      invFun := fun z =>
        ⟨(E.symm (fun p => (z p).val.1), E.symm (fun p => (z p).val.2)), by
          apply E.injective; ext p; simpa [poly] using (z p).property⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext
        apply Prod.ext <;> exact E.symm_apply_apply _
      right_inv := by intro z; funext p; apply Subtype.ext; apply Prod.ext <;> simp }
  rw [count, Nat.card_congr eq, Nat.card_pi]
  exact prod_attach q.primeFactors (fun p => count (p ^ q.factorization p) r s)

private def box (n : ℕ) : Finset (ℕ × ℕ) :=
  range n ×ˢ range n

private def solutions (n : ℕ) (r s : ℤ) : Finset (ℕ × ℕ) :=
  (box n).filter fun z => (n : ℤ) ∣ poly r s z.1 z.2

private lemma reps {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    count n r s = (solutions n r s).card := by
  have : NeZero n := ⟨hn.ne'⟩
  let e : Sol n r s ≃ ↥(solutions n r s) :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨(x.val, y.val),
          mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_range.mpr x.val_lt, mem_range.mpr y.val_lt⟩,
              (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [poly] using h)⟩⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨(x, y), by
          have t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (mem_filter.mp h).2
          simpa [poly] using t⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext
        exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
      right_inv := by
        rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext
        obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp h).1
        exact
          Prod.ext (ZMod.val_cast_of_lt (mem_range.mp hx))
            (ZMod.val_cast_of_lt (mem_range.mp hy)) }
  exact (Nat.card_congr e).trans (by simp)

private lemma liftExpand {p M : ℕ} (hM : 0 < M) (pM : p ∣ M) (r s : ℤ) (x y i j : ℕ)
    (ok : (M : ℤ) ∣ poly r s x y) :
    ((M * p : ℕ) : ℤ) ∣ poly r s (x + M * i) (y + M * j) ↔
      ((poly r s x y / M : ℤ) : ZMod p) + (2 * (x : ZMod p) - s) * i +
          (2 * (y : ZMod p) + r) * j =
        0 := by
  let Q := poly r s x y / (M : ℤ)
  have q : poly r s x y = (M : ℤ) * Q := by exact (Int.mul_ediv_cancel' ok).symm
  have ex :
    poly r s (x + M * i) (y + M * j) =
      (M : ℤ) * (Q + (2 * x - s) * i + (2 * y + r) * j + M * (i ^ 2 + j ^ 2)) :=
    by dsimp only [poly] at q ⊢; linear_combination q
  rw [ex, Nat.cast_mul,
    Int.mul_dvd_mul_iff_left (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne'), ←
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have m0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr pM; push_cast
  rw [m0, zero_mul, add_zero]

private lemma digitsCount {p : ℕ} (hp : p.Prime) (A B C : ZMod p) (h : A ≠ 0 ∨ B ≠ 0) :
    ((box p).filter fun z => C + A * z.1 + B * z.2 = 0).card = p := by
  have : Fact p.Prime := ⟨hp⟩
  have one (A B : ZMod p) (nz : B ≠ 0) :
    ((box p).filter fun z => C + A * z.1 + B * z.2 = 0).card = p := by
    refine Eq.trans ?_ (card_range p); apply card_bij (fun (z : ℕ × ℕ) _ => z.1)
    · intro z hz; exact (mem_product.mp (mem_filter.mp hz).1).1
    · rintro ⟨x, y⟩ h ⟨u, v⟩ g eq; change x = u at eq; subst u
      have a := (mem_filter.mp h).2; have b := (mem_filter.mp g).2; dsimp only at a b
      have e : (y : ZMod p) = v := mul_left_cancel₀ nz (by linear_combination a - b)
      have v1 := (mem_product.mp (mem_filter.mp h).1).2
      have v2 := (mem_product.mp (mem_filter.mp g).1).2
      exact
        Prod.ext rfl
          (by
            simpa only [ZMod.val_cast_of_lt (mem_range.mp v1),
              ZMod.val_cast_of_lt (mem_range.mp v2)] using congrArg ZMod.val e)
    · intro x hx; let z := -(C + A * x) / B
      refine
        ⟨(x, z.val), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_range.mpr z.val_lt⟩, ?_⟩,
          rfl⟩
      dsimp only; rw [ZMod.natCast_zmod_val]; dsimp [z]; field_simp; ring
  rcases h with h | h
  · refine Eq.trans ?_ (one B A h); apply card_bij (fun (z : ℕ × ℕ) _ => z.swap)
    · rintro ⟨x, y⟩ g; obtain ⟨q, e⟩ := mem_filter.mp g
      obtain ⟨x', y'⟩ := mem_product.mp q
      exact
        mem_filter.mpr
          ⟨mem_product.mpr ⟨y', x'⟩, by dsimp [Prod.swap] at e ⊢; linear_combination e⟩
    · intro _ _ _ _ eq; exact Prod.swap_injective eq
    · rintro ⟨x, y⟩ g; obtain ⟨q, e⟩ := mem_filter.mp g
      obtain ⟨x', y'⟩ := mem_product.mp q
      exact
        ⟨(y, x),
          mem_filter.mpr
            ⟨mem_product.mpr ⟨y', x'⟩, by dsimp only at e ⊢; linear_combination e⟩,
          rfl⟩
  · exact one A B h

private lemma liftCount {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (pM : p ∣ M) (r s : ℤ)
    (smooth :
      ∀ x y : ZMod p, poly (r : ZMod p) s x y = 0 → 2 * x - s ≠ 0 ∨ 2 * y + r ≠ 0) :
    count (M * p) r s = count M r s * p := by
  let A := solutions M r s
  let B (z : ℕ × ℕ) :=
    (box p).filter fun w =>
      ((poly r s z.1 z.2 / (M : ℤ) : ℤ) : ZMod p) + (2 * (z.1 : ZMod p) - s) * w.1 +
          (2 * (z.2 : ZMod p) + r) * w.2 =
        0
  have eq (z : ℕ × ℕ) (hz : z ∈ A) : (B z).card = p := by
    apply digitsCount hp
    apply smooth
    have t :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        ((Int.natCast_dvd_natCast.mpr pM).trans (mem_filter.mp hz).2)
    simpa [poly] using t
  rw [reps (Nat.mul_pos hM hp.pos), reps hM, ←
    sum_const_nat (s := A) (m := p) (f := fun z => (B z).card) eq, ← card_sigma]
  symm
  apply card_bij (fun w _ => (w.1.1 + M * w.2.1, w.1.2 + M * w.2.2))
  · rintro ⟨⟨x, y⟩, i, j⟩ hw; obtain ⟨ha, hb⟩ := mem_sigma.mp hw
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hb).1; rw [mem_range] at hx hy hi hj
    have fit {x i : ℕ} (hx : x < M) (hi : i < p) : x + M * i < M * p := by
      nlinarith [Nat.mul_le_mul_left M (show i + 1 ≤ p by omega)]
    exact
      mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (fit hx hi), mem_range.mpr (fit hy hj)⟩, by
          push_cast
          exact
            (liftExpand hM pM r s _ _ _ _ (mem_filter.mp ha).2).mpr (mem_filter.mp hb).2⟩
  · rintro ⟨⟨x, y⟩, i, j⟩ h ⟨⟨a, b⟩, u, v⟩ g e
    have l := (mem_product.mp (mem_filter.mp (mem_sigma.mp h).1).1)
    have m := (mem_product.mp (mem_filter.mp (mem_sigma.mp g).1).1)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have digits {x y i j : ℕ} (hx : x < M) (hy : y < M) (e : x + M * i = y + M * j) :
      x = y ∧ i = j := by
      exact
        ⟨by
          simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
            Nat.mod_eq_of_lt hy] using congrArg (· % M) e,
          by
          simpa only [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hx,
            Nat.div_eq_of_lt hy, zero_add] using congrArg (· / M) e⟩
    obtain ⟨rfl, rfl⟩ := digits (mem_range.mp l.1) (mem_range.mp m.1) e1
    obtain ⟨rfl, rfl⟩ := digits (mem_range.mp l.2) (mem_range.mp m.2) e2; rfl
  · rintro ⟨a, b⟩ h; let x := a % M; let y := b % M; let i := a / M; let j := b / M
    have ax : x + M * i = a := Nat.mod_add_div ..
    have by' : y + M * j = b := Nat.mod_add_div ..; have xl : x < M := Nat.mod_lt _ hM
    have yl : y < M := Nat.mod_lt _ hM; have bounds := mem_product.mp (mem_filter.mp h).1
    have il : i < p :=
      (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact mem_range.mp bounds.1)
    have jl : j < p :=
      (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact mem_range.mp bounds.2)
    have tot := (mem_filter.mp h).2; change ((M * p : ℕ) : ℤ) ∣ poly r s a b at tot
    rw [← ax, ← by'] at tot; push_cast at tot
    have d : (M : ℤ) ∣ poly r s x y := by
      have e := ((Int.natCast_dvd_natCast.mpr (dvd_mul_right M p)).trans tot)
      obtain ⟨c, hc⟩ := e
      refine ⟨c - ((2 * x - s) * i + (2 * y + r) * j + M * (i ^ 2 + j ^ 2)), ?_⟩
      unfold poly at hc ⊢; linear_combination hc
    refine
      ⟨⟨(x, y), (i, j)⟩,
        mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr xl, mem_range.mpr yl⟩, d⟩,
            mem_filter.mpr
              ⟨mem_product.mpr ⟨mem_range.mpr il, mem_range.mpr jl⟩,
                (liftExpand hM pM r s _ _ _ _ d).mp tot⟩⟩,
        Prod.ext ax by'⟩

private lemma smoothPowers {p : ℕ} (hp : p.Prime) (r s : ℤ)
    (h : ∀ x y : ZMod p, poly (r : ZMod p) s x y = 0 → 2 * x - s ≠ 0 ∨ 2 * y + r ≠ 0)
    (k : ℕ) : count (p ^ (k + 1)) r s = count p r s * p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p (k + 1),
      liftCount (pow_pos hp.pos _) hp (dvd_pow_self _ (Nat.succ_ne_zero k)) _ _ h, ih,
      pow_succ p k, mul_assoc]

private abbrev FieldSol {p : ℕ} (r s : ZMod p) :=
  { z : ZMod p × ZMod p // poly r s z.1 z.2 = 0 }

private lemma two (r s : ℤ) (pr : ¬((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ s)) (k : ℕ) :
    count (2 ^ (k + 1)) r s = (if Odd r ∧ Odd s then 2 ^ (k + 2) else 2 ^ (k + 1)) := by
  let a : ZMod 2 := r; let b : ZMod 2 := s
  have non : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! z
    exact
      pr
        ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.2⟩
  have smooth : ∀ x y : ZMod 2, poly a b x y = 0 → 2 * x - b ≠ 0 ∨ 2 * y + a ≠ 0 := by
    intro x y _; have z : (2 : ZMod 2) = 0 := by decide
    simpa only [z, zero_mul, zero_sub, neg_ne_zero, zero_add, or_comm] using non
  have cnt :
    ∀ a b : ZMod 2,
      a ≠ 0 ∨ b ≠ 0 → Nat.card (FieldSol a b) = (if a = 1 ∧ b = 1 then 4 else 2) := by
    intro a b h; rw [Nat.card_eq_fintype_card]
    fin_cases a <;> fin_cases b <;> decide +kernel
  have odd (x : ℤ) : (x : ZMod 2) = 1 ↔ Odd x := by
    rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff', Int.odd_iff]; rfl
  rw [smoothPowers Nat.prime_two r s smooth]; change Nat.card (FieldSol a b) * 2 ^ k = _
  rw [cnt _ _ non]; dsimp only [a, b]; simp only [odd]; split_ifs <;> ring

private lemma inert {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (r s : ℤ)
    (pr : ¬((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s)) (k : ℕ) :
    count (p ^ (k + 1)) r s = (p + 1) * p ^ k := by
  have : Fact p.Prime := ⟨hp⟩; let a : ZMod p := r; let b : ZMod p := s
  have ab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! z
    exact
      pr
        ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.2⟩
  have aniso {x y : ZMod p} (e : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
    have h : y = 0 := by
      by_contra ne
      exact
        ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := x) ne (by linear_combination e) h3
    rw [h] at e
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      pow_eq_zero_iff] at e
    exact ⟨e, h⟩
  have denom (t : ZMod p) : 1 + t ^ 2 ≠ 0 := by
    intro h
    have e := aniso (x := 1) (y := t) (by simpa using h); exact one_ne_zero e.1
  have smooth (x y : ZMod p) (e : poly a b x y = 0) : 2 * x - b ≠ 0 ∨ 2 * y + a ≠ 0 := by
    by_contra! z
    have h : x ^ 2 + y ^ 2 = 0 := by
      unfold poly at e
      linear_combination -e + x * z.1 + y * z.2
    obtain ⟨h1, h2⟩ := aniso h; rw [h1, h2] at z
    simp only [mul_zero, zero_sub, neg_eq_zero, zero_add] at z
    exact ab.elim (· z.2) (· z.1)
  let X (t : ZMod p) := (b - a * t) / (1 + t ^ 2)
  have Xeq (t : ZMod p) : X t * (1 + t ^ 2) = b - a * t := div_mul_cancel₀ _ (denom t)
  let f : Option (ZMod p) → FieldSol a b := fun o =>
    match o with
    | none => ⟨(0, -a), by simp [poly]; ring⟩
    | some t =>
      ⟨(X t, t * X t), by dsimp only; unfold poly; linear_combination X t * (Xeq t)⟩
  have Xzero {t : ZMod p} (h : X t = 0) : b = a * t := by
    have e := Xeq t
    rw [h, zero_mul] at e; linear_combination -e
  have no {t : ZMod p} (e : f none = f (some t)) : False := by
    have h := congrArg Subtype.val e; change (0, -a) = (X t, t * X t) at h
    obtain ⟨l, q⟩ := Prod.mk.inj h; rw [← l, mul_zero] at q
    have az : a = 0 := neg_eq_zero.mp q; have bz := Xzero l.symm; rw [az, zero_mul] at bz
    exact ab.elim (· az) (· bz)
  have inj : Function.Injective f := by
    rintro (_ | t) (_ | z) e
    · rfl
    · exact (no e).elim
    · exact (no e.symm).elim
    · have h := congrArg Subtype.val e; change (X t, t * X t) = (X z, z * X z) at h
      obtain ⟨eq, h⟩ := Prod.mk.inj h; rw [← eq] at h; congr 1; by_cases az : X t = 0
      · have u := Xzero az; have v := Xzero (eq ▸ az)
        have na : a ≠ 0 := by intro h; rw [h, zero_mul] at u; exact ab.elim (· h) (· u)
        exact mul_left_cancel₀ na (u.symm.trans v)
      · exact mul_right_cancel₀ az h
  have onto : Function.Surjective f := by
    rintro ⟨⟨x, y⟩, h⟩; change poly a b x y = 0 at h; unfold poly at h
    by_cases z : x = 0
    · subst x; have yz : y * (y + a) = 0 := by linear_combination h
      rcases mul_eq_zero.mp yz with l | l
      · subst y; by_cases aa : a = 0
        · refine ⟨none, Subtype.ext (Prod.ext rfl ?_)⟩; change -a = 0; rw [aa, neg_zero]
        · let t := b / a
          have xe : X t = 0 := by
            dsimp [X, t]
            rw [mul_div_cancel₀ _ aa, sub_self, zero_div]
          refine ⟨some t, Subtype.ext ?_⟩; change (X t, t * X t) = (0, 0)
          rw [xe, mul_zero]
      · exact ⟨none, Subtype.ext (Prod.ext rfl (by change -a = y; linear_combination -l))⟩
    · let t := y / x; have yt : t * x = y := div_mul_cancel₀ _ z
      have eq : X t = x := by
        apply (div_eq_iff (denom t)).mpr; apply mul_right_cancel₀ z
        rw [← yt] at h; linear_combination -h
      refine ⟨some t, Subtype.ext ?_⟩; change (X t, t * X t) = (x, y); rw [eq, yt]
  rw [smoothPowers hp r s smooth]; congr 1; change Nat.card (FieldSol a b) = p + 1
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)]; simp [Nat.card_eq_fintype_card]

private lemma minusOneInt {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (k : ℕ) :
    ∃ i : ℤ, ((p ^ (k + 1) : ℕ) : ℤ) ∣ i ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast e)
    have l := Nat.le_of_dvd (by decide : 0 < 2) d; have low := hp.two_le; omega
  induction k with
  | zero =>
    obtain ⟨z, h⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z; refine ⟨i, ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -h
  | succ k ih =>
    obtain ⟨i, t, ht⟩ := ih; let M := p ^ (k + 1)
    have dm : p ∣ M := dvd_pow_self _ (Nat.succ_ne_zero k)
    have m0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dm
    have eq : i ^ 2 + 1 = (M : ℤ) * t := ht
    have ii : (i : ZMod p) ≠ 0 := by
      intro e
      have z := congrArg (fun x : ℤ => (x : ZMod p)) eq; simp [e, m0] at z
    let w : ZMod p := -(t : ZMod p) / (2 * i)
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective w
    have m : (p : ℤ) ∣ (t + 2 * i * j + M * j ^ 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [hj, m0, zero_mul, add_zero]; dsimp [w]; field_simp; ring
    obtain ⟨v, hv⟩ := m; refine ⟨i + M * j, v, ?_⟩; rw [pow_succ p (k + 1), Nat.cast_mul]
    change _ = ((M : ℤ) * p) * v; linear_combination eq + (M : ℤ) * hv

private abbrev Prods (q : ℕ) (n : ℤ) :=
  { z : ZMod q × ZMod q // z.1 * z.2 = n }

private lemma splitMap {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (k : ℕ) (r s : ℤ) :
    count (p ^ (k + 1)) r s = Nat.card (Prods (p ^ (k + 1)) (r ^ 2 + s ^ 2)) := by
  let q := p ^ (k + 1); obtain ⟨i, hi⟩ := minusOneInt hp h1 k; let I : ZMod q := i
  have z : I ^ 2 = -1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hi
    push_cast at h; linear_combination h
  have unit2 : IsUnit (2 : ZMod q) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k) (a := 2)).mpr; intro d
    have t := Nat.le_of_dvd (by decide : 0 < 2) d; have low := hp.two_le; omega
  let H : ZMod q := (2 : ZMod q)⁻¹; have two : 2 * H = 1 := ZMod.mul_inv_of_unit _ unit2
  let A : ZMod q := r; let B : ZMod q := s
  let E (x _y : ZMod q) := 2 * x - B; let F (_x y : ZMod q) := 2 * y + A
  let X (u v : ZMod q) := H * (H * (u + v) + B)
  let Y (u v : ZMod q) := H * (-I * H * (u - v) - A)
  have hA (u v : ZMod q) : E (X u v) (Y u v) = H * (u + v) := by
    dsimp [E, X]
    linear_combination (H * (u + v) + B) * two
  have hB (u v : ZMod q) : F (X u v) (Y u v) = -I * H * (u - v) := by
    dsimp [F, Y]
    linear_combination (-I * H * (u - v) - A) * two
  have idP (x y : ZMod q) :
    (E x y + I * F x y) * (E x y - I * F x y) - (A ^ 2 + B ^ 2) = 4 * poly A B x y := by
    dsimp [E, F, poly]; linear_combination -(2 * y + A) ^ 2 * z
  have inv1 (u v : ZMod q) : E (X u v) (Y u v) + I * F (X u v) (Y u v) = u := by
    rw [hA, hB]; linear_combination -H * (u - v) * z + u * two
  have inv2 (u v : ZMod q) : E (X u v) (Y u v) - I * F (X u v) (Y u v) = v := by
    rw [hA, hB]; linear_combination H * (u - v) * z + v * two
  apply Nat.card_congr
  refine
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨(E x y + I * F x y, E x y - I * F x y), ?_⟩,
      invFun := fun ⟨⟨u, v⟩, h⟩ => ⟨(X u v, Y u v), ?_⟩, left_inv := ?_, right_inv := ?_ }
  · change _ = ((r ^ 2 + s ^ 2 : ℤ) : ZMod q); push_cast; change _ = A ^ 2 + B ^ 2
    linear_combination idP x y + 4 * h
  · have zz := idP (X u v) (Y u v); rw [inv1, inv2] at zz
    change u * v = ((r ^ 2 + s ^ 2 : ℤ) : ZMod q) at h; push_cast at h
    change u * v = A ^ 2 + B ^ 2 at h; rw [h, sub_self] at zz
    change poly A B (X u v) (Y u v) = 0
    linear_combination -(H ^ 2) * zz - (2 * H + 1) * poly A B (X u v) (Y u v) * two
  · rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext; apply Prod.ext
    · change X _ _ = x; dsimp [X, E, F]
      linear_combination (x * (2 * H + 1) - B * H) * two
    · change Y _ _ = y; dsimp [Y, E, F]
      linear_combination -2 * H ^ 2 * (2 * y + A) * z + (y * (2 * H + 1) + A * H) * two
  · rintro ⟨⟨u, v⟩, h⟩; exact Subtype.ext (Prod.ext (inv1 u v) (inv2 u v))

private lemma prodFiber {q : ℕ} (hq : 0 < q) (x : ℕ) (n : ℤ) :
    Nat.card { y : ZMod q // (x : ZMod q) * y = n } =
      if ((q.gcd x : ℕ) : ℤ) ∣ n then q.gcd x else 0 := by
  let f : ZMod q →+ ZMod q := AddMonoidHom.mulLeft (x : ZMod q); let d := q.gcd x
  have possible : (∃ y : ZMod q, (x : ZMod q) * y = n) ↔ (d : ℤ) ∣ n := by
    constructor
    · rintro ⟨y, e⟩; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
      have g :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (x * t) n q).mp (by push_cast; exact e)
      exact
        (dvd_sub_left
              (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q x))
                t)).mp
          ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q x)).trans g)
    · rintro ⟨z, rfl⟩; refine ⟨(Nat.gcdB q x) * z, ?_⟩
      have e := congrArg (fun v : ℤ => (v : ZMod q)) (Nat.gcd_eq_gcd_ab q x)
      push_cast at e ⊢; simp only [ZMod.natCast_self, zero_mul, zero_add] at e
      change _ = (↑(q.gcd x) : ZMod q) * _; rw [e]; ring
  by_cases yes : (d : ℤ) ∣ n
  · rw [ite_eq_left yes]; obtain ⟨y, h⟩ := possible.mpr yes
    have hz : Nat.card { y : ZMod q // (x : ZMod q) * y = n } = Nat.card f.ker := by
      rw [← h]; exact Nat.card_congr (f.fiberEquivKer y)
    have im : f.range = AddSubgroup.zmultiples (x : ZMod q) := by
      ext z; constructor
      · rintro ⟨y, rfl⟩; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
        exact
          ⟨t, by change t • (x : ZMod q) = x * (t : ZMod q); rw [zsmul_eq_mul, mul_comm]⟩
      · rintro ⟨t, rfl⟩
        exact
          ⟨t, by change (x : ZMod q) * t = t • (x : ZMod q); rw [zsmul_eq_mul, mul_comm]⟩
    have prod := f.ker.card_mul_index
    rw [AddSubgroup.index_ker, im, Nat.card_zmultiples, ZMod.addOrderOf_coe _ hq.ne',
      Nat.card_zmod] at prod
    rw [hz]; have dg : d ∣ q := Nat.gcd_dvd_left ..
    exact
      Nat.eq_of_mul_eq_mul_right
        (Nat.div_pos (Nat.le_of_dvd hq dg) (Nat.gcd_pos_of_pos_left _ hq))
        (prod.trans (Nat.mul_div_cancel' dg).symm)
  · rw [ite_eq_right yes]
    have : IsEmpty { y : ZMod q // (x : ZMod q) * y = n } :=
      ⟨fun y => yes (possible.mp ⟨y.val, y.property⟩)⟩
    exact Nat.card_of_isEmpty

private lemma prodTotal {q : ℕ} (hq : 0 < q) (n : ℤ) :
    Nat.card (Prods q n) =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ n then d * (q / d).totient else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  classical
  let fiber (x : Fin q) := { y : ZMod q // (x.val : ZMod q) * y = n }
  have same {i j : Fin q} (eq : i = j) {u : fiber i} {v : fiber j} (e : u.val = v.val) :
    HEq u v := by subst j; exact heq_of_eq (Subtype.ext e)
  let e : Prods q n ≃ Σ x : Fin q, fiber x :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨⟨x.val, x.val_lt⟩, y, by simpa using h⟩,
      invFun := fun ⟨x, y⟩ => ⟨(x.val, y.val), y.property⟩,
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩
        exact Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) rfl),
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        apply Sigma.ext (Fin.ext (ZMod.val_cast_of_lt hx))
        exact same (Fin.ext (ZMod.val_cast_of_lt hx)) rfl }
  let val (d : ℕ) : ℕ := if (d : ℤ) ∣ n then d else 0
  rw [Nat.card_congr e, Nat.card_sigma]
  change ∑ x : Fin q, Nat.card { y : ZMod q // (x.val : ZMod q) * y = n } = _
  simp_rw [prodFiber hq]; rw [Fin.sum_univ_eq_sum_range (fun x => val (q.gcd x))]
  change (∑ x ∈ range q, val (q.gcd x)) = _
  rw [←
    sum_fiberwise_of_maps_to (g := q.gcd) (t := q.divisors)
      (fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q x, hq.ne'⟩)]
  apply sum_congr rfl; intro d hd
  have e' :
    (∑ x ∈ (range q).filter (fun x => q.gcd x = d), val (q.gcd x)) =
      ((range q).filter (fun x => q.gcd x = d)).card * val d :=
    by apply sum_const_nat; intro i hi; rw [(mem_filter.mp hi).2]
  rw [e', ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]; unfold val
  split_ifs <;> simp [mul_comm]

private def localTerm (r s : ℤ) (p k : ℕ) : ℕ :=
  let q := p ^ k
  let h := min k ((r ^ 2 + s ^ 2).natAbs.factorization p)
  if p = 2 then (if Odd r ∧ Odd s then 2 * q else q)
  else
    if p % 4 = 3 then (p + 1) * p ^ (k - 1)
    else if h < k then (h + 1) * q.totient else k * q.totient + q

private lemma splitTotal {p : ℕ} (hp : p.Prime) (k : ℕ) (n : ℤ) (hn : n ≠ 0) :
    let K := k + 1
    let H := min K (n.natAbs.factorization p)
    Nat.card (Prods (p ^ K) n) =
      if H < K then (H + 1) * (p ^ K).totient else K * (p ^ K).totient + p ^ K := by
  intro K H; let q := p ^ K; let phi := q.totient
  let term (d : ℕ) := if (d : ℤ) ∣ n then d * (q / d).totient else 0
  have z : 0 < q := pow_pos hp.pos _
  rw [prodTotal z]; change ∑ d ∈ q.divisors, term d = _
  have indexSum : (∑ j ∈ range (K + 1), term (p ^ j)) = ∑ d ∈ q.divisors, term d := by
    apply sum_bij (fun j _ => p ^ j)
    · intro j hj
      exact
        Nat.mem_divisors.mpr
          ⟨pow_dvd_pow p (by simpa only [mem_range, Nat.lt_succ_iff] using hj), z.ne'⟩
    · intro i _ j _ v; exact (Nat.pow_right_injective hp.one_lt v)
    · intro d hd
      obtain ⟨j, b, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
      exact ⟨j, mem_range.mpr (by omega), rfl⟩
    · intro _ _; rfl
  have g (j : ℕ) (h : j ≤ K) : ((p ^ j : ℕ) : ℤ) ∣ n ↔ j ≤ H := by
    rw [Int.ofNat_dvd_left, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)]
    dsimp [H]; omega
  have small (j : ℕ) (h : j < K) : term (p ^ j) = if j ≤ H then phi else 0 := by
    unfold term; by_cases good : j ≤ H
    · rw [ite_eq_left ((g j h.le).mpr good), ite_eq_left good]
      have eq : K = (K - j - 1) + 1 + j := by omega
      have div : q / p ^ j = p ^ ((K - j - 1) + 1) := by
        change p ^ K / p ^ j = _
        nth_rw 1 [eq, pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
      rw [div, Nat.totient_prime_pow_succ hp]; change _ = (p ^ (k + 1)).totient
      rw [Nat.totient_prime_pow_succ hp, ← mul_assoc, ← pow_add]; congr 2; dsimp [K] at *
      omega
    · rw [ite_eq_right (mt (g j h.le).mp good), ite_eq_right good]
  rw [← indexSum, sum_range_succ]
  have v : (∑ j ∈ range K, term (p ^ j)) = (min K (H + 1)) * phi := by
    calc
      _ = ∑ j ∈ range K, if j ≤ H then phi else 0 :=
        sum_congr rfl (fun j hj => small j (mem_range.mp hj))
      _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          show ((range K).filter (· ≤ H)) = range (min K (H + 1)) by ext; simp,
          card_range]
        rfl
  rw [v]; have le : H ≤ K := min_le_left ..; by_cases h : H < K
  · rw [ite_eq_left h, min_eq_right (by omega),
      show term (p ^ K) = 0 by exact ite_eq_right (mt (g K le_rfl).mp (by omega)),
      add_zero]
  · have e : H = K := by omega
    rw [ite_eq_right h, min_eq_left (by omega),
      show term (p ^ K) = q by
        unfold term
        rw [ite_eq_left ((g _ le_rfl).mpr e.ge), Nat.div_self z, Nat.totient_one,
          mul_one]]

private lemma localAll {p q : ℕ} (hp : p.Prime) (pq : p ∣ q) (k : ℕ) (r s : ℤ)
    (pr : (Int.gcd r s).Coprime q) : count (p ^ (k + 1)) r s = localTerm r s p (k + 1) := by
  have non : ¬((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun h => primMod hp pq pr h.1 h.2
  by_cases t : p = 2
  · subst p; rw [two _ _ non]; simp only [localTerm, ite_true]; split_ifs <;> ring
  · by_cases h : p % 4 = 3
    · rw [inert hp h _ _ non]; simp [localTerm, t, h]
    · have one : p % 4 = 1 := by have o := hp.eq_two_or_odd.resolve_left t; omega
      have nz : r ^ 2 + s ^ 2 ≠ 0 := by
        intro e; have r0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
        have s0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
        exact non ⟨r0 ▸ dvd_zero _, s0 ▸ dvd_zero _⟩
      rw [splitMap hp one, splitTotal hp k _ nz]
      simp only [localTerm, ite_eq_right t, ite_eq_right h]

private lemma entire {q : ℕ} (hq : 0 < q) (r s : ℤ) (pr : (Int.gcd r s).Coprime q) :
    count q r s = ∏ p ∈ q.primeFactors, localTerm r s p (q.factorization p) := by
  rw [crtCount hq]; apply prod_congr rfl; intro p hp
  obtain ⟨pp, pq, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k, ek⟩ :=
    Nat.exists_eq_succ_of_ne_zero (pp.factorization_pos_of_dvd hq.ne' pq).ne'
  rw [ek]; exact localAll pp pq k r s pr

private lemma sameSlope {q : ℕ} (hq : 0 < q) (x y u v : ℤ) :
    gaussian (shear x y q - shear u v q) ↔ (x : ZMod q) = u ∧ (y : ZMod q) = v := by
  have ⟨a, b⟩ := arr x y (q := q); have ⟨c, d⟩ := arr u v (q := q); unfold gaussian
  rw [Complex.sub_re, Complex.sub_im, a, b, c, d, ← sub_div, ← sub_div, ← Int.cast_sub, ←
    Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg (b := u - x), ← dvd_neg (b := v - y),
    neg_sub, neg_sub, ← integ hq, ← integ hq]
  aesop

/--
**Projection degrees of the lines $(\lambda z,z)$ for a sheared Gaussian lattice.**
Put $R=\mathbf Z[i]$, let $q\ge2$ and $r,s\in\mathbf Z$ with $\gcd(r,s)$ coprime to $q$,
and set $w=(r+is)/q$ and
$$L_w=\{(g+dw,c+id):g\in R,\ c,d\in\mathbf Z\}\subseteq\mathbf C^2.$$
For $\lambda\in\mathbf C$ let $P(\lambda)=\{(c,d)\in\mathbf Z^2:(\lambda(c+id),c+id)\in L_w\}$
and let $D(\lambda)$ be the index of $P(\lambda)$ in $\mathbf Z^2$, taken as $0$ when infinite.
Then:
- $D(\lambda)\ne0$ if and only if $\lambda\in\mathbf Q(i)$; $q$ divides $D(\lambda)$; and
  $D(\lambda)=q$ implies $q\lambda\in R$;
- $D(0)=q$;
- for all $x,y\in\mathbf Z$, $D((x+iy)/q)=q^2/\gcd(q,x^2+y^2-sx+ry)$;
- for all $x,y,u,v\in\mathbf Z$, $(x+iy)/q-(u+iv)/q\in R$ if and only if $x\equiv u$ and
  $y\equiv v\pmod q$;
- the number of $(x,y)\in(\mathbf Z/q)^2$ with $D((x+iy)/q)=q$, computed with representatives
  in $[0,q)$, is the product of local factors over $p^k\parallel q$. For $p=2$ the factor is
  $2^{k+1}$ if $r,s$ are both odd and $2^k$ otherwise. For $p\equiv3\pmod4$ it is
  $(p+1)p^{k-1}$. Otherwise put $h=\min(k,v_p(r^2+s^2))$: if $h<k$ the factor is
  $(h+1)\varphi(p^k)$, and if $h=k$ it is $k\varphi(p^k)+p^k$;
- for $(r,s)=(3,4)$ this number is $65$, $300$ and $108$ at $q=25$, $125$ and $65$.

Source: Jacob Tsimerman, [AWS 2023: Special Point Problems](https://swc-math.github.io/aws/2023/2023TsimermanNotes.pdf#page=25), §3.1.3, Lemma 3.3 and Exercise 3.4, p. 25, which defines the lattice $L_w$ and treats $w\notin\mathbf Q(i)$. This theorem takes $w=(r+is)/q\in\mathbf Q(i)$; all its clauses are derived here.
-/
public theorem minimal_projection_degrees_in_sheared_gaussian_tori (q : ℕ) (hq : 2 ≤ q)
    (r s : ℤ) (pr : (Int.gcd r s).Coprime q) [NeZero q] :
    let z (a b : ℤ) : ℂ := (a : ℂ) + b * Complex.I
    let w := z r s / q
    let frac (a b : ℤ) : ℂ := z a b / q
    let L (u v : ℂ) : Prop := ∃ a b c d : ℤ, u = z a b + d * w ∧ v = z c d
    let factor (p k : ℕ) : ℕ :=
      let Q := p ^ k
      let h := min k ((r ^ 2 + s ^ 2).natAbs.factorization p)
      if p = 2 then (if Odd r ∧ Odd s then 2 * Q else Q)
      else
        if p % 4 = 3 then (p + 1) * p ^ (k - 1)
        else if h < k then (h + 1) * Q.totient else k * Q.totient + Q
    ∃ P : ℂ → AddSubgroup (ℤ × ℤ),
      let D (b : ℂ) : ℕ := (P b).index
      let S : Finset (ZMod q × ZMod q) :=
        Finset.univ.filter (fun t => D (frac t.1.val t.2.val) = q)
      (∀ b : ℂ, ∀ c d : ℤ, (c, d) ∈ P b ↔ L (b * z c d) (z c d)) ∧
        (∀ b : ℂ,
            (D b ≠ 0 ↔ ∃ a c : ℚ, b.re = a ∧ b.im = c) ∧
              q ∣ D b ∧ (D b = q → ∃ x y : ℤ, b = frac x y)) ∧
          D 0 = q ∧
            (∀ x y : ℤ,
                D (frac x y) = q ^ 2 / (q.gcd (x ^ 2 + y ^ 2 - s * x + r * y).natAbs)) ∧
              (∀ x y u v : ℤ,
                  (∃ a b : ℤ, frac x y - frac u v = z a b) ↔
                    (x : ZMod q) = u ∧ (y : ZMod q) = v) ∧
                S.card = ∏ p ∈ q.primeFactors, factor p (q.factorization p) ∧
                  (r = 3 →
                    s = 4 →
                      (q = 25 → S.card = 65) ∧
                        (q = 125 → S.card = 300) ∧ (q = 65 → S.card = 108)) := by
  intro z w frac L factor
  have hq' : 0 < q := by omega
  refine ⟨periods w, ?_⟩
  intro D S
  have gz (t : ℂ) : gaussian t ↔ ∃ a b : ℤ, t = z a b := by
    constructor
    · rintro ⟨a, b, ha, hb⟩
      exact ⟨a, b, Complex.ext (by simpa [z] using ha) (by simpa [z] using hb)⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b, by simp [z], by simp [z]⟩
  have countS : S.card = count q r s := by
    classical
    have : NeZero q := ⟨hq'.ne'⟩
    let E : ↥S ≃ Sol q r s :=
      {
        toFun := fun ⟨t, h⟩ =>
          ⟨t, by
            have e := (minIff hq' r s t.1.val t.2.val pr).mp (mem_filter.mp h).2
            simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using e⟩,
        invFun := fun ⟨t, h⟩ =>
          ⟨t,
            mem_filter.mpr
              ⟨mem_univ _,
                (minIff hq' r s t.1.val t.2.val pr).mpr
                  (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h)⟩⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    simpa [count] using Nat.card_congr E
  have index : S.card = ∏ p ∈ q.primeFactors, factor p (q.factorization p) :=
    countS.trans (entire hq' r s pr)
  refine ⟨?_, ?_, leastDeg hq' r s pr, fun x y => deg hq' r s x y pr, ?_, index, ?_⟩
  · intro b c d; change gaussian (b * z c d - d * w) ↔ _; rw [gz]; constructor
    · rintro ⟨a, g, e⟩; exact ⟨a, g, c, d, by linear_combination e, rfl⟩
    · rintro ⟨a, g, c', d', e, f⟩
      have eq : (d : ℂ) = d' := by
        exact_mod_cast (show d = d' by simpa [z] using congrArg Complex.im f)
      exact ⟨a, g, by rw [e, eq]; ring⟩
  · intro b; obtain ⟨div, x, y, hx, hy⟩ := force hq' r s pr b
    refine ⟨criterion hq' r s pr b, div, ?_⟩; intro h
    change (periods (shear r s q) b).index = q at h; rw [h] at hx hy; refine ⟨x, y, ?_⟩
    change b = shear x y q; apply Complex.ext
    · rw [(arr x y (q := q)).1]; apply (eq_div_iff (by positivity)).mpr; linarith
    · rw [(arr x y (q := q)).2]; apply (eq_div_iff (by positivity)).mpr; linarith
  · intro x y u v; rw [← gz]; exact sameSlope hq' _ _ _ _
  · rintro rfl rfl; constructor
    · rintro rfl; rw [index]; decide +kernel
    · constructor <;> rintro rfl <;> rw [index] <;> decide +kernel


end GaussianTorusComplements
