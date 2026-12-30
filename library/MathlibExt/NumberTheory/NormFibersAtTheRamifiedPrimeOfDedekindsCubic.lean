/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # Norm fibers at the ramified prime of Dedekind's cubic -/
namespace MetaMathlibExt
namespace RamifiedCubicNorm
noncomputable section
open Finset
private abbrev R (p h : ℕ) :=
  ZMod (p ^ h)

private def splitNorm {A : Type*} [CommRing A] (p : ℕ) (u : A × A × A) : A :=
  u.1 * (u.2.1 ^ 2 + p * u.2.2 ^ 2)

private abbrev solutions (p h w : ℕ) :=
  { u : R p h × R p h × R p h // splitNorm p u = (w : R p h) }

private def C (p h w : ℕ) :=
  Nat.card (solutions p h w)

private def residue {m : ℕ} (M : 0 < m) : ZMod m ≃ Fin m := by
  let nz : NeZero m := ⟨M.ne'⟩;
  exact
    ⟨fun x ↦ ⟨x.val, ZMod.val_lt x⟩, fun x ↦ (x.val : ZMod m), ZMod.natCast_zmod_val, fun i ↦
      Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩

private def digits {a b : ℕ} (B : 0 < b) : Fin (a * b) ≃ Fin a × Fin b
    where
  toFun x := (⟨x.val / b, (Nat.div_lt_iff_lt_mul B).mpr x.isLt⟩, ⟨x.val % b, Nat.mod_lt _ B⟩)
  invFun
    z :=
    ⟨z.1.val * b + z.2.val, by
      have I := Nat.mul_le_mul_right b (Nat.succ_le_of_lt z.1.isLt);
      rw [Nat.succ_mul] at I; omega⟩
  left_inv x := Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
  right_inv
    z :=
    Prod.ext
      (Fin.ext (by simp [Nat.add_comm, Nat.add_mul_div_right, z.2.isLt, B, Nat.div_eq_of_lt]))
      (Fin.ext (by simp [Nat.add_mod, Nat.mod_eq_of_lt z.2.isLt]))

private lemma countGood {p : ℕ} [fp : Fact p.Prime] (h w : ℕ) :
    Nat.card { u : solutions p (h + 1) w // ¬p ∣ u.val.2.1.val } =
      (p - 1) * p ^ (2 * h + 1) := by
  classical
  let K := R p (h + 1); let nz : NeZero (p ^ (h + 1)) := ⟨pow_ne_zero _ fp.out.ne_zero⟩;
  let red := ZMod.castHom (dvd_pow_self p (by omega : h + 1 ≠ 0)) (ZMod p);
  have rd (y : K) : red y = 0 ↔ p ∣ y.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
    exact ZMod.natCast_eq_zero_iff ..
  let Y := { y : K // ¬p ∣ y.val };
  have good (y : Y) (z : K) : IsUnit (y.val ^ 2 + p * z ^ 2) := by
    let a : K := y.val ^ 2 + p * z ^ 2;
    have E : red a ≠ 0 := by
      dsimp [a];
      rw [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_mul, add_zero];
      exact pow_ne_zero _ (mt (rd _).mp y.prop)
    change IsUnit a; rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime];
    exact (fp.out.coprime_iff_not_dvd.mpr (mt (rd _).mpr E)).symm.pow_right _
  let e : { u : solutions p (h + 1) w // ¬p ∣ u.val.2.1.val } ≃ Y × K :=
    ⟨fun u ↦ (⟨u.val.val.2.1, u.prop⟩, u.val.val.2.2), fun z ↦
      ⟨⟨((w : K) * ↑(good z.1 z.2).unit⁻¹, z.1.val, z.2), by
          change (w : K) * ↑(good z.1 z.2).unit⁻¹ * (good z.1 z.2).unit = w;
          rw [mul_assoc, Units.inv_mul, mul_one]⟩,
        z.1.prop⟩,
      by
      rintro ⟨⟨⟨x, y, z⟩, E⟩, Y⟩; apply Subtype.ext; apply Subtype.ext; apply Prod.ext;
      · apply (good ⟨y, Y⟩ z).mul_right_cancel;
        change
          (w : K) * ↑(good ⟨y, Y⟩ z).unit⁻¹ * (good ⟨y, Y⟩ z).unit = x * (y ^ 2 + p * z ^ 2);
        rw [mul_assoc, Units.inv_mul, mul_one]; exact E.symm
      rfl, fun _ ↦ rfl⟩
  let sizeY :=
    ((residue (pow_pos fp.out.pos (h + 1))).trans
      ((finCongr (pow_succ p h)).trans (digits fp.out.pos)));
  let eY : Y ≃ (Fin (p ^ h) × { j : Fin p // j.val ≠ 0 }) := by
    let f (y : Y) : Fin (p ^ h) × { j : Fin p // j.val ≠ 0 } :=
      ((sizeY y.val).1,
        ⟨(sizeY y.val).2, by
          change y.val.val % p ≠ 0;
          exact mt Nat.dvd_of_mod_eq_zero y.prop⟩)
    apply Equiv.ofBijective f; constructor
    · intro a b h; apply Subtype.ext; apply sizeY.injective;
      change
        ((sizeY a.val).1, (⟨(sizeY a.val).2, _⟩ : { j : Fin p // j.val ≠ 0 })) =
          ((sizeY b.val).1, ⟨(sizeY b.val).2, _⟩) at h;
      exact Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2)
    · rintro ⟨a, ⟨b, B⟩⟩; let v := sizeY.symm (a, b);
      have E : sizeY v = (a, b) := sizeY.apply_symm_apply _;
      have z : ¬p ∣ v.val := by
        intro d; apply B;
        have H := congrArg (fun k : Fin (p ^ h) × Fin p ↦ k.2.val) E;
        change v.val % p = b.val at H; rw [Nat.mod_eq_zero_of_dvd d] at H; exact H.symm
      exact
        ⟨⟨v, z⟩,
          Prod.ext (congrArg (fun s : Fin (p ^ h) × Fin p ↦ s.1) E)
            (Subtype.ext (congrArg (fun s : Fin (p ^ h) × Fin p ↦ s.2) E))⟩
  have cp : Nat.card { j : Fin p // j.val ≠ 0 } = p - 1 := by
    let np : NeZero p := ⟨fp.out.ne_zero⟩;
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
    have Z : (univ.filter (fun j : Fin p ↦ j.val ≠ 0)) = univ.erase 0 := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]; apply not_congr;
      constructor; · intro h; apply Fin.ext; simpa using h
      rintro rfl; simp
    rw [Z, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr eY, Nat.card_prod, cp, Nat.card_fin,
    Nat.card_zmod, show 2 * h + 1 = h + (h + 1) by omega, pow_add];
  ring

private abbrev Fsol (p h w : ℕ) :=
  { u : Fin (p ^ h) × Fin (p ^ h) × Fin (p ^ h) //
    u.1.val * (u.2.1.val ^ 2 + p * u.2.2.val ^ 2) ≡ w [MOD p ^ h] }

private def natModel {p : ℕ} (P : 0 < p) (h w : ℕ) : Fsol p h w ≃ solutions p h w := by
  let e := (residue (pow_pos P h)).symm; apply (e.prodCongr (e.prodCongr e)).subtypeEquiv;
  intro t;
  change
    _ ↔
      (t.1.val : R p h) * ((t.2.1.val : R p h) ^ 2 + p * (t.2.2.val : R p h) ^ 2) =
        (w : R p h);
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff]

private def bad (p h w : ℕ) :=
  { u : Fsol p (h + 1) w // p ∣ u.val.2.1.val }

private lemma recurBad {p : ℕ} (P : 0 < p) (h t : ℕ) :
    Nat.card (bad p h (p * t)) = p ^ 2 * C p h t := by
  classical
  let m := p ^ h; have M : 0 < m := pow_pos P h; have E : p ^ (h + 1) = p * m := pow_succ' ..;
  have E' : p ^ (h + 1) = m * p := pow_succ ..;
  let a : Fin (p ^ (h + 1)) ≃ Fin p × Fin m := (finCongr E).trans (digits M);
  let b : Fin (p ^ (h + 1)) ≃ Fin m × Fin p := (finCongr E').trans (digits P)
  have law (x z v : ℕ) :
    x * ((v * p) ^ 2 + p * z ^ 2) ≡ p * t [MOD p ^ (h + 1)] ↔
      (x % m) * ((z % m) ^ 2 + p * v ^ 2) ≡ t [MOD m] := by
    have V : x * ((v * p) ^ 2 + p * z ^ 2) = p * (x * (z ^ 2 + p * v ^ 2)) := by ring
    rw [V, E];
    have c : x * (z ^ 2 + p * v ^ 2) ≡ (x % m) * ((z % m) ^ 2 + p * v ^ 2) [MOD m] :=
      (Nat.mod_modEq x m).symm.mul (((Nat.mod_modEq z m).symm.pow 2).add_right _);
    exact ⟨fun H ↦ c.symm.trans (H.mul_left_cancel' P.ne'), fun H ↦ (c.trans H).mul_left' _⟩
  let f (u : bad p h (p * t)) : (Fin p × Fin p) × Fsol p h t := by
    let x := u.val.val.1;
    let y := u.val.val.2.1; let z := u.val.val.2.2;
    have Y : y.val / p * p = y.val := Nat.div_mul_cancel u.prop;
    exact
      (((a x).1, (a z).1),
        ⟨((a x).2, (a z).2, (b y).1),
          (law x.val z.val (y.val / p)).mp (by rw [Y]; exact u.val.prop)⟩)
  let g (u : (Fin p × Fin p) × Fsol p h t) : bad p h (p * t) := by
    let x := a.symm (u.1.1, u.2.val.1); let y := b.symm (u.2.val.2.2, ⟨0, P⟩);
    let z := a.symm (u.1.2, u.2.val.2.1);
    have X : x.val % m = u.2.val.1.val :=
      congrArg (fun s : Fin p × Fin m ↦ s.2.val) (a.apply_symm_apply _);
    have Z : z.val % m = u.2.val.2.1.val :=
      congrArg (fun s : Fin p × Fin m ↦ s.2.val) (a.apply_symm_apply _);
    have Y : y.val = u.2.val.2.2.val * p := by change _ + 0 = _; rw [add_zero]
    refine ⟨⟨(x, y, z), ?_⟩, ?_⟩;
    · change x.val * (y.val ^ 2 + p * z.val ^ 2) ≡ p * t [MOD p ^ (h + 1)]; rw [Y, law, X, Z];
      exact u.2.prop
    rw [Y]; exact dvd_mul_left ..
  let e : bad p h (p * t) ≃ (Fin p × Fin p) × Fsol p h t :=
    ⟨f, g, by
      intro u; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact a.symm_apply_apply _
      · apply Prod.ext
        · apply b.injective; change b (b.symm _) = _; rw [b.apply_symm_apply]; apply Prod.ext
          · rfl
          · exact Fin.ext (Nat.mod_eq_zero_of_dvd u.prop).symm
        · exact a.symm_apply_apply _, by
      intro u; apply Prod.ext
      · apply Prod.ext <;> exact congrArg (fun q : Fin p × Fin m ↦ q.1) (a.apply_symm_apply _)
      · apply Subtype.ext; apply Prod.ext
        · exact congrArg (fun q : Fin p × Fin m ↦ q.2) (a.apply_symm_apply _)
        · apply Prod.ext
          · exact congrArg (fun q : Fin p × Fin m ↦ q.2) (a.apply_symm_apply _)
          · exact congrArg (fun q : Fin m × Fin p ↦ q.1) (b.apply_symm_apply _)⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fin,
    Nat.card_congr (natModel P h t), sq];
  rfl

private lemma recurrence {p : ℕ} [fp : Fact p.Prime] (h w : ℕ) :
    C p (h + 1) w =
      (p - 1) * p ^ (2 * h + 1) + (if p ∣ w then p ^ 2 * C p h (w / p) else 0) := by
  classical
  let badP (u : solutions p (h + 1) w) : Prop := p ∣ u.val.2.1.val;
  have X : Nat.card { u : solutions p (h + 1) w // badP u } = Nat.card (bad p h w) := by
    symm;
    apply Nat.card_congr; apply (natModel fp.out.pos _ _).subtypeEquiv; intro x;
    change p ∣ x.val.2.1.val ↔ p ∣ ((x.val.2.1.val : R p (h + 1))).val;
    rw [ZMod.val_natCast_of_lt x.val.2.1.isLt]
  have F := Nat.card_congr (Equiv.sumCompl badP); rw [Nat.card_sum, X, countGood] at F;
  unfold C; rw [← F, add_comm]; congr 1; by_cases W : p ∣ w
  · rw [ite_eq_left W]; obtain ⟨t, rfl⟩ := W; rw [Nat.mul_div_cancel_left _ fp.out.pos];
    exact recurBad fp.out.pos h t
  · rw [ite_eq_right W]; apply Nat.card_eq_zero.mpr; left; constructor; intro x;
    let z := x.val.val; have H := x.val.prop; apply W;
    apply (H.dvd_iff (dvd_pow_self p (by omega : h + 1 ≠ 0))).mp; apply dvd_mul_of_dvd_right;
    exact dvd_add (dvd_pow x.prop (by decide : 2 ≠ 0)) (dvd_mul_right ..)

private lemma zeroLaw {p : ℕ} [fp : Fact p.Prime] (h : ℕ) :
    C p h 0 = p ^ (2 * h) + h * (p - 1) * p ^ (2 * h - 1) := by
  induction h with
  | zero =>
    have X : Subsingleton (R p 0) := by simp only [R, pow_zero]; infer_instance
    have Q : C p 0 0 = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨(0, 0, 0), by simp [splitNorm]⟩⟩⟩;
    simpa using Q
  | succ h ih =>
    rw [recurrence, ite_eq_left (dvd_zero p), Nat.zero_div, ih]
    cases h with
    | zero => simp; ring
    | succ h =>
      have I : 2 * h.succ.succ - 1 = 2 * h + 3 := by omega
      have J : 2 * h.succ - 1 = 2 * h + 1 := by omega
      rw [I, J, show 2 * h.succ + 1 = 2 * h + 3 by omega,
        show 2 * h.succ.succ = 2 * h + 4 by omega, show 2 * h.succ = 2 * h + 2 by omega];
      simp only [pow_add]; ring

private lemma unitLaw {p : ℕ} [fp : Fact p.Prime] (v k t : ℕ) (K : v < k) (T : ¬p ∣ t) :
    C p k (p ^ v * t) = (v + 1) * (p - 1) * p ^ (2 * k - 1) := by
  induction v generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_zero, one_mul, recurrence, ite_eq_right T];
    simp [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  | succ v
    ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0);
    have V : v < k := by omega
    rw [pow_succ', Nat.mul_assoc, recurrence, ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ fp.out.pos, ih k V];
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * k + 1 = (2 * k - 1) + 2 by omega,
      pow_add];
    ring

private lemma Fnorm {S : Type*} [CommRing S] (p : ℕ) (x : S)
    (y : QuadraticAlgebra S (-(p : S)) 0) :
    Algebra.norm S (x, y) = x * (y.re ^ 2 + p * y.im ^ 2) := by
  let Q := QuadraticAlgebra S (-(p : S)) 0;
  have D :
    Algebra.lmul S (S × Q) (x, y) =
      (Algebra.lmul S S x).prodMap (DistribSMul.toLinearMap S Q y) :=
    by ext z <;> rfl
  rw [Algebra.norm_apply, D, LinearMap.det_prodMap, ← Algebra.norm_apply, Algebra.norm_self,
    QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def];
  simp; ring

private lemma countA {p h : ℕ} [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra (R p h) A] (e : A ≃ₐ[R p h] (R p h × QuadraticAlgebra (R p h) (-(p : R p h)) 0))
    (w : ℕ) : Nat.card { a : A // Algebra.norm (R p h) a = (w : R p h) } = C p h w := by
  let f : A ≃ R p h × R p h × R p h :=
    e.toEquiv.trans ((Equiv.refl _).prodCongr (QuadraticAlgebra.equivProd ..));
  apply Nat.card_congr; apply f.subtypeEquiv; intro a; rw [← Algebra.norm_eq_of_algEquiv e a];
  change Algebra.norm (R p h) ((e a).1, (e a).2) = _ ↔ _; rw [Fnorm]; rfl

end
end RamifiedCubicNorm
open RamifiedCubicNorm

/-- **Norm fibers at the ramified prime of Dedekind’s cubic.**

Let $K$ be defined by $X^3+X^2-2X+8$ and put $p=503$. The completion calculation for
Keith Conrad’s example is an input: at precision $h\ge0$, with $R=\mathbb Z/p^h$ (trivial at
$h=0$, where the zero target has $1$ preimage),
the integer ring modulo $p^h$ is isomorphic as an $R$-algebra to
$R\times R[t]/(t^2+p)$. The simple and repeated roots modulo 503 in this sign convention
are 204 and 149. In the product coordinates the algebra norm is $x(y^2+pz^2)$.
For a nonzero target with valuation $v < h$ there are $(v+1)(p-1)p^{2h-1}$ preimages.
The zero target has $p^{2h}+h(p-1)p^{2h-1}$ preimages. At precision one these counts
are 252506 and 505515, respectively.

Source: Brian Conrad, [A non-primitive ring of integers](https://math.stanford.edu/~conrad/154Page/handouts/nonprim.pdf#page=2),
Stanford Math 154, §2, pp. 1–2, gives the cubic and its discriminant. The norm fiber
counts are derived here from the completion input. -/
public theorem norm_fibers_at_the_ramified_prime_of_dedekinds_cubic (h : ℕ)
    (A : Type*) [CommRing A] [Algebra (ZMod (503 ^ h)) A]
    (e : A ≃ₐ[ZMod (503 ^ h)] (ZMod (503 ^ h) × QuadraticAlgebra (ZMod (503 ^ h)) (-503) 0)) :
    let p := 503;
    let S := ZMod (p ^ h)
    (∀ a : A, Algebra.norm S a = (e a).1 * ((e a).2.re ^ 2 + 503 * (e a).2.im ^ 2)) ∧
      (∀ x : ZMod 503, x ^ 3 + x ^ 2 - 2 * x + 8 = (x - 204) * (x - 149) ^ 2) ∧
        Nat.card { a : A // Algebra.norm S a = 0 } =
            p ^ (2 * h) + h * (p - 1) * p ^ (2 * h - 1) ∧
          ∀ w : S,
            w ≠ 0 →
              ∃ v t : ℕ,
                v < h ∧
                  ¬p ∣ t ∧
                    w.val = p ^ v * t ∧
                      Nat.card { a : A // Algebra.norm S a = w } =
                        (v + 1) * (p - 1) * p ^ (2 * h - 1) := by
  let prime503 : Fact (Nat.Prime 503) := ⟨by decide +kernel⟩; intro p S
  have fact (x : ZMod 503) : x ^ 3 + x ^ 2 - 2 * x + 8 = (x - 204) * (x - 149) ^ 2 := by
    have C : (503 : ZMod 503) = 0 := ZMod.natCast_self 503
    linear_combination (x ^ 2 - 165 * x + 9004) * C
  refine ⟨?_, fact, ?_, ?_⟩
  · intro a; rw [← Algebra.norm_eq_of_algEquiv e]; exact Fnorm 503 (e a).1 (e a).2
  · simpa only [Nat.cast_zero] using (countA (p := 503) A e 0).trans (zeroLaw h)
  · intro w W;
    obtain ⟨v, t, T, E⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd ((ZMod.val_eq_zero w).not.mpr W) p
        (by decide +kernel);
    have V : v < h := by
      have B := w.val_lt; rw [E] at B;
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < p)).mp;
      exact
        lt_of_le_of_lt
          (Nat.le_mul_of_pos_right _
            ((show 0 < t from
              Nat.pos_of_ne_zero (by intro z; apply T; rw [z]; exact dvd_zero p))))
          B
    refine ⟨v, t, V, T, E, ?_⟩;
    have K : w = ((p ^ v * t : ℕ) : S) := by rw [← E, ZMod.natCast_zmod_val]
    rw [K]; exact (countA (p := 503) A e (p ^ v * t)).trans (unitLaw v h t V T)

end MetaMathlibExt
