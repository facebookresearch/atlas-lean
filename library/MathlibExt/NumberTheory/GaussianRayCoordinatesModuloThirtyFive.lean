/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Residue units and ray classes of the Gaussian integers modulo 35 -/

namespace MetaMathlibExt
open Finset
private abbrev O :=
  QuadraticAlgebra (ZMod 35) (-1) 0

private abbrev K :=
  QuadraticAlgebra (ZMod 7) (-1) 0

private abbrev A :=
  ZMod 4 × ZMod 4 × ZMod 48

private abbrev B :=
  ZMod 4 × ZMod 48

private abbrev T :=
  ZMod 5 × ZMod 5 × K

private abbrev w : K :=
  ⟨1, 4⟩

private def l5 : ZMod 35 →+* ZMod 5 :=
  ZMod.castHom (by decide) _

private def l7 : ZMod 35 →+* ZMod 7 :=
  ZMod.castHom (by decide) _

private def proj (z : O) : T :=
  (l5 z.re + 2 * l5 z.im, l5 z.re - 2 * l5 z.im, ⟨l7 z.re, l7 z.im⟩)

private def join (x : ZMod 5) (y : ZMod 7) : ZMod 35 :=
  ((21 * x.val + 15 * y.val : ℕ) : ZMod 35)

private def back (t : T) : O :=
  ⟨join (3 * (t.1 + t.2.1)) t.2.2.re, join (4 * (t.1 - t.2.1)) t.2.2.im⟩

private theorem left (z : O) : back (proj z) = z := by
  obtain ⟨x, y⟩ := z
  exact (by decide +kernel : ∀ x y : ZMod 35, back (proj ⟨x, y⟩) = ⟨x, y⟩) x y

private theorem right (t : T) : proj (back t) = t := by
  obtain ⟨u, v, x, y⟩ := t
  exact
    (by decide +kernel :
        ∀ u v : ZMod 5, ∀ x y : ZMod 7, proj (back (u, v, ⟨x, y⟩)) = (u, v, ⟨x, y⟩))
      u v x y

private theorem proj_mul (x y : O) : proj (x * y) = proj x * proj y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; apply Prod.ext
  · simp [proj, QuadraticAlgebra.mk_mul_mk];
    linear_combination -(l5 b * l5 d) * (by decide : (5 : ZMod 5) = 0)
  · apply Prod.ext
    · simp [proj, QuadraticAlgebra.mk_mul_mk];
      linear_combination -(l5 b * l5 d) * (by decide : (5 : ZMod 5) = 0)
    · apply QuadraticAlgebra.ext <;> simp [proj, QuadraticAlgebra.mk_mul_mk]

private def powers (a : A) : T :=
  (2 ^ a.1.val, 2 ^ a.2.1.val, w ^ a.2.2.val)

private def rep (a : A) :=
  back (powers a)

private theorem powers_add (a b : A) : powers (a + b) = powers a * powers b := by
  have h5 : ∀ a b : ZMod 4, (2 : ZMod 5) ^ (a + b).val = 2 ^ a.val * 2 ^ b.val := by
    decide +kernel
  have h7 : ∀ a b : ZMod 48, w ^ (a + b).val = w ^ a.val * w ^ b.val := by decide +kernel
  exact Prod.ext (h5 _ _) (Prod.ext (h5 _ _) (h7 _ _))

private theorem inject : Function.Injective powers := by
  have h5 : Function.Injective fun a : ZMod 4 ↦ (2 : ZMod 5) ^ a.val := by
    unfold Function.Injective; decide +kernel
  have h7 : Function.Injective fun a : ZMod 48 ↦ w ^ a.val := by
    unfold Function.Injective
    decide +kernel
  intro a b h;
  exact
    Prod.ext (h5 (congrArg Prod.fst h))
      (Prod.ext (h5 (congrArg (fun t ↦ t.2.1) h)) (h7 (congrArg (fun t ↦ t.2.2) h)))

private theorem hom (a b : A) : rep (a + b) = rep a * rep b := by
  apply (show Function.LeftInverse back proj from left).injective; rw [proj_mul];
  simp only [rep, right, powers_add]

private theorem norm (z : O) : IsUnit z ↔ z.norm.val.Coprime 35 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← ZMod.isUnit_iff_coprime,
    ZMod.natCast_zmod_val]

private theorem cover (z : O) : IsUnit z ↔ ∃ a : A, rep a = z := by
  rw [norm];
  have nz : z.norm.val.Coprime 35 ↔ (proj z).1 ≠ 0 ∧ (proj z).2.1 ≠ 0 ∧ (proj z).2.2 ≠ 0 := by
    obtain ⟨x, y⟩ := z
    exact
      (by decide +kernel :
          ∀ x y : ZMod 35,
            (QuadraticAlgebra.norm (⟨x, y⟩ : O)).val.Coprime 35 ↔
              (proj ⟨x, y⟩).1 ≠ 0 ∧ (proj ⟨x, y⟩).2.1 ≠ 0 ∧ (proj ⟨x, y⟩).2.2 ≠ 0)
        x y
  rw [nz];
  have e5 : ∀ x : ZMod 5, x ≠ 0 ↔ ∃ n : ZMod 4, (2 : ZMod 5) ^ n.val = x := by decide +kernel
  have e7 (v : K) : v ≠ 0 ↔ ∃ n : ZMod 48, w ^ n.val = v := by
    obtain ⟨x, y⟩ := v
    exact
      (by decide +kernel :
          ∀ x y : ZMod 7, (⟨x, y⟩ : K) ≠ 0 ↔ ∃ n : ZMod 48, w ^ n.val = ⟨x, y⟩)
        x y
  constructor
  · rintro ⟨u, v, w⟩; obtain ⟨a, aa⟩ := (e5 _).mp u; obtain ⟨b, bb⟩ := (e5 _).mp v;
    obtain ⟨c, cc⟩ := (e7 _).mp w
    refine ⟨(a, b, c), ?_⟩;
    rw [rep, show powers (a, b, c) = proj z from Prod.ext aa (Prod.ext bb cc), left]
  · rintro ⟨a, rfl⟩; simp only [rep, right];
    exact ⟨(e5 _).mpr ⟨_, rfl⟩, (e5 _).mpr ⟨_, rfl⟩, (e7 _).mpr ⟨_, rfl⟩⟩

private def coord (a : A) : B :=
  (a.2.1 - 3 * a.1, a.2.2 - 12 * (a.1.val : ZMod 48))

private theorem add_coord (a b : A) : coord (a + b) = coord a + coord b := by
  have h :
    ∀ a b : ZMod 4,
      12 * ((a + b).val : ZMod 48) = 12 * (a.val : ZMod 48) + 12 * (b.val : ZMod 48) :=
    by decide +kernel
  apply Prod.ext
  · change _ - 3 * (a.1 + b.1) = _; dsimp [coord]; ring
  · change (a.2.2 + b.2.2) - 12 * ((a.1 + b.1).val : ZMod 48) = _; rw [h]; dsimp [coord]; ring

private def tor : Finset O :=
  {1, ⟨0, 1⟩, -1, ⟨0, -1⟩}

private theorem kernel : ∀ a, coord a = 0 ↔ rep a ∈ tor := by decide +kernel

private theorem srj (b : B) : coord (0, b.1, b.2) = b := by rcases b with ⟨x, y⟩; simp [coord]

private def os : Fin 10 → ℕ :=
  ![1, 2, 3, 4, 6, 8, 12, 16, 24, 48]

private def counts : Fin 10 → ℕ :=
  ![1, 3, 2, 12, 6, 16, 24, 32, 32, 64]

private def period (b : B) :=
  ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48].find? fun t : ℕ ↦ decide (t • b = 0)).getD 0

private theorem hist :
    ∀ i : Fin 10, (univ.filter (fun b : B ↦ period b = os i)).card = counts i := by
  decide +kernel

private theorem ord (b : B) : period b = addOrderOf b := by
  have h1 : period b • b = 0 := (by decide +kernel : ∀ x : B, period x • x = 0) b
  apply dvd_antisymm _ (addOrderOf_dvd_of_nsmul_eq_zero h1)
  have h : addOrderOf b ∣ 48 :=
    addOrderOf_dvd_of_nsmul_eq_zero ((by decide +kernel : ∀ x : B, 48 • x = 0) b)
  exact
    (by decide +kernel : ∀ x : B, ∀ d ∈ (48 : ℕ).divisors, d • x = 0 → period x ∣ d) _ _
      (Nat.mem_divisors.mpr ⟨h, by decide⟩) (addOrderOf_nsmul_eq_zero b)

/-- **Two coordinates for Gaussian ray classes modulo 35**

For a unit $z=x+iy$ modulo 35 (that is, $\gcd(x^2+y^2,35)=1$) put $x+2y=2^A$ and $x-2y=2^B$ modulo
5, and $x+iy=(1+4i)^C$ modulo 7. These coordinates parametrize all 768 units, with $A,B$ modulo 4
and $C$ modulo 48. Multiplication adds the three exponents. The unit $i$ has coordinates
$(1,3,12)$, so the map $(A,B,C)\mapsto(B-3A,C-12A)$ has kernel $\{1,i,-1,-i\}$. It gives
$C_4\times C_{48}$ with generators represented by $6+14i$ and $1+25i$. Of the 192 classes, the
counts at orders $1,2,3,4,6,8,12,16,24,48$ are $1,3,2,12,6,16,24,32,32,64$. The class-number-one
property of the Gaussian integers and the ray exact sequence identify this quotient with the ray
class group; the proof computes the quotient, not a defining polynomial of its class field.

Source: Henri Cohen and Peter Stevenhagen, [Computational class field theory](https://arxiv.org/pdf/0802.3843#page=5),
§2, (2.7)–(2.8), pp. 5–6, and §4, p. 10. The coordinates at modulus 35 are derived here. -/
public theorem gaussian_ray_coordinates_modulo_thirty_five :
    let O := QuadraticAlgebra (ZMod 35) (-1) 0
    let K := QuadraticAlgebra (ZMod 7) (-1) 0
    let A := ZMod 4 × ZMod 4 × ZMod 48
    let B := ZMod 4 × ZMod 48
    let l := ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5)
    let q := ZMod.castHom (by decide : 7 ∣ 35) (ZMod 7)
    let C (a : ZMod 4 × ZMod 4 × ZMod 48) : ZMod 4 × ZMod 48 :=
      (a.2.1 - 3 * a.1, a.2.2 - 12 * (a.1.val : ZMod 48))
    ∃ E : A → O,
      Function.Injective E ∧
        (∀ z : O, IsUnit z ↔ ∃ a, E a = z) ∧
          (∀ a b, E (a + b) = E a * E b) ∧
            (∀ a,
                (l (E a).re + 2 * l (E a).im, l (E a).re - 2 * l (E a).im,
                    (⟨q (E a).re, q (E a).im⟩ : K)) =
                  (2 ^ a.1.val, 2 ^ a.2.1.val, (⟨1, 4⟩ : K) ^ a.2.2.val)) ∧
              (∀ z : O, IsUnit z ↔ (z.re.val ^ 2 + z.im.val ^ 2).Coprime 35) ∧
                (∀ a b, C (a + b) = C a + C b) ∧
                  Function.Surjective C ∧
                    (∀ a, C a = 0 ↔ E a ∈ ({1, ⟨0, 1⟩, -1, ⟨0, -1⟩} : Finset O)) ∧
                      E (1, 3, 12) = ⟨0, 1⟩ ∧
                        E (2, 3, 24) = ⟨6, 14⟩ ∧
                          C (2, 3, 24) = (1, 0) ∧
                            E (0, 0, 1) = ⟨1, 25⟩ ∧
                              C (0, 0, 1) = (0, 1) ∧
                                Fintype.card A = 768 ∧
                                  Fintype.card B = 192 ∧
                                    (∀ i : Fin 10,
                                      (univ.filter fun x : B ↦
                                            addOrderOf x =
                                              ![1, 2, 3, 4, 6, 8, 12, 16, 24, 48] i).card =
                                        ![1, 3, 2, 12, 6, 16, 24, 32, 32, 64] i) := by
  intro o k a b l q c
  refine
    ⟨rep, ?_, cover, hom, ?_, ?_, add_coord, fun x ↦ ⟨_, srj x⟩, kernel, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · intro x y h; apply inject; simpa only [rep, right] using congrArg proj h
  · intro x; exact right (powers x)
  · intro z; rw [norm]; obtain ⟨x, y⟩ := z;
    exact
      (by decide +kernel :
          ∀ x y : ZMod 35,
            (QuadraticAlgebra.norm (⟨x, y⟩ : O)).val.Coprime 35 ↔
              (x.val ^ 2 + y.val ^ 2).Coprime 35)
        x y
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i; change (univ.filter (fun x : B ↦ addOrderOf x = os i)).card = counts i;
    simp only [← ord]; exact hist i

end MetaMathlibExt
