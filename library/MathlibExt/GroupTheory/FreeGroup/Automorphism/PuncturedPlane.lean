/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwo
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import MathlibExt.GroupTheory.FreeGroup.Hopfian

/-!
# Loops in the grid and automorphisms of the free group of rank two

The free group `F` with basis `a`, `b` reads the paths in the grid with the vertices `ℤ²`: the
abelianization `pos` gives the end of a path, and the conjugates of the commutator of `a` and `b`
are the loops around the squares. A word is a *ray* if it is a nonnegative power of the image of `a`
under an automorphism that fixes the commutator. There is a ray over every point, unique up to
conjugation by the powers of the commutator, and the loops along the rays generate the kernel of
`pos`.

Loops around the squares, one for each square, that generate the kernel of `pos` form a basis of it.
If an automorphism fixes the commutator and has no nonzero periodic vector in `ℤ²`, the rays can be
chosen so that it permutes this basis.

For the stabilizer of the commutator, a shear and a quarter-turn implement the Euclidean
algorithm on the first column of the abelianized automorphism. Four quarter-turns give
conjugation by the commutator, accounting for the remaining inner automorphisms.
-/

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open Multiplicative

/-- The free group of rank two. -/
public abbrev F := FreeGroup (Fin 2)
/-- The abelianization `ℤ²` of the free group of rank two. -/
public abbrev Deck := Multiplicative ℤ × Multiplicative ℤ
/-- The free group with the basis `ℤ²`. -/
public abbrev K := FreeGroup Deck

/-- The abelianization of the free group of rank two, by the two exponent sums. -/
@[expose] public def pos : F →* Deck :=
  (BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted.coord 0).prod
    (BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted.coord 1)

/-- The commutator of the two generators. -/
@[expose] public def meridian : F :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- The automorphism acts on the abelianization without nonzero periodic vectors. -/
@[expose] public def ExpandingPlane (β : MulAut F) :=
  ∃ A : MulAut Deck, (∀ w, pos (β w) = A (pos w)) ∧
    ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1

/-- The first generator. -/
public abbrev a : F := FreeGroup.of 0
/-- The second generator. -/
public abbrev b : F := FreeGroup.of 1
/-- The point of `ℤ²` with given coordinates. -/
public abbrev point (x y : ℤ) : Deck := (ofAdd x, ofAdd y)

-- The point of the first generator.
public theorem pos_a : pos a = point 1 0 := rfl
-- The point of the second generator.
public theorem pos_b : pos b = point 0 1 := rfl
-- The commutator lies in the kernel of the abelianization.
public theorem pos_c : pos meridian = 1 := by
  simp [meridian, mul_assoc]

-- The product of two points in coordinates.
public theorem pnt_mul (i j k l : ℤ) : point i j * point k l = point (i + k) (j + l) := rfl

-- The commutator in terms of the generators.
public theorem c_eq : meridian = a * b * a⁻¹ * b⁻¹ := rfl

-- The powers of a point in coordinates.
public theorem point_pow (x y : ℤ) (n : ℕ) :
    point x y ^ n = point (n * x) (n * y) := by
  apply Prod.ext <;> apply toAdd.injective <;>
    simp only [Prod.pow_fst, Prod.pow_snd, point, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd]

-- The coordinates of a point are unique.
public theorem point_inj {x y z w : ℤ} (h : point x y = point z w) : x = z ∧ y = w :=
  ⟨congrArg (fun x : Deck => x.1.toAdd) h, congrArg (fun x : Deck => x.2.toAdd) h⟩

open MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted
  (action coord iaInner) in
-- Two automorphisms of the free group of rank two with the same action on the abelianization differ
-- by an inner automorphism: a reformulation of `iaInner`.
public theorem nielsen (β γ : MulAut F) (he : ∀ w, pos (β w) = pos (γ w)) :
    ∃ v, β = MulAut.conj v * γ := by
  let α := β * γ⁻¹
  have h (w : F) : pos (α w) = pos w := by
    rw [show α w = β (γ⁻¹ w) from rfl, he, MulAut.apply_inv_self]
  have h1 : action α = 1 := by
    change (Matrix.of fun i j => (coord i (α (FreeGroup.of j))).toAdd) = 1
    ext i j
    fin_cases i
    · exact (congrArg (fun z : Deck => z.1.toAdd) (h (FreeGroup.of j))).trans
        (by fin_cases j <;> rfl)
    · exact (congrArg (fun z : Deck => z.2.toAdd) (h (FreeGroup.of j))).trans
        (by fin_cases j <;> rfl)
  obtain ⟨v, hv⟩ := iaInner α h1
  exact ⟨v, by rw [hv]; exact (inv_mul_cancel_right β γ).symm⟩

section Readings

variable {G : Type} [Group G]

/- The action of `ℤ²` by translation on the functions on `ℤ²`. -/
private def sensor (G : Type) [Group G] : Deck →* MulAut (Deck → G) where
  toFun z := {
    toFun u i := u (i * z)
    invFun u i := u (i * z⁻¹)
    left_inv u := by ext i; simp
    right_inv u := by ext i; simp
    map_mul' _ _ := rfl }
  map_one' := by ext u i; change u (i * 1) = u i; rw [mul_one]
  map_mul' z w := by ext u i; change u (i * (z * w)) = u (i * z * w); rw [mul_assoc]

/- The homomorphism to a semidirect product that records weights along the edges. -/
private def edgeLift (f : Fin 2 → Deck → G) : F →* (Deck → G) ⋊[sensor G] Deck :=
  FreeGroup.lift fun i => ⟨f i, pos (FreeGroup.of i)⟩

/-- The product of the weights `f` along the edges of the path that a word describes from the point
`z`. -/
public def edgeRead (f : Fin 2 → Deck → G) (w : F) (z : Deck) : G := (edgeLift f w).left z

-- The reading of a product.
public theorem edgeRead_mul (f : Fin 2 → Deck → G) (u v : F) (z : Deck) :
    edgeRead f (u * v) z = edgeRead f u z * edgeRead f v (z * pos u) := by
  have h : SemidirectProduct.rightHom.comp (edgeLift f) = pos := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, edgeLift, FreeGroup.lift_apply_of]; rfl
  have hr : (edgeLift f u).right = pos u := DFunLike.congr_fun h u
  rw [edgeRead, map_mul, SemidirectProduct.mul_left, hr]; rfl

-- The reading of a generator is the weight of its edge.
public theorem edgeRead_of (f : Fin 2 → Deck → G) (i : Fin 2) (z : Deck) :
    edgeRead f (FreeGroup.of i) z = f i z := by
  rw [edgeRead, edgeLift, FreeGroup.lift_apply_of]

-- The reading of the trivial word.
public theorem edgeRead_one (f : Fin 2 → Deck → G) (z : Deck) : edgeRead f 1 z = 1 := by
  rw [edgeRead, map_one]; rfl

-- The reading of an inverse.
public theorem edgeRead_inv (f : Fin 2 → Deck → G) (w : F) (z : Deck) :
    edgeRead f w⁻¹ z = (edgeRead f w (z * (pos w)⁻¹))⁻¹ := by
  have h := edgeRead_mul f w⁻¹ w z
  rw [inv_mul_cancel, edgeRead_one, map_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

variable (f : Deck → G)

/- A step in the row `j` of the plane that multiplies by the value of `f`. -/
private def stepRow (j : ℤ) : Equiv.Perm (ℤ × G) where
  toFun z := (z.1 + 1, f (point z.1 j) * z.2)
  invFun z := (z.1 - 1, (f (point (z.1 - 1) j))⁻¹ * z.2)
  left_inv z := by simp
  right_inv z := by simp

private theorem stepRow_succ (i j : ℤ) :
    (stepRow f j ^ (i + 1)) (0, 1) = stepRow f j ((stepRow f j ^ i) (0, 1)) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]

private theorem stepRow_fst (i j : ℤ) : ((stepRow f j ^ i) (0, 1)).1 = i := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [stepRow_succ]; exact congrArg (· + 1) ih
  | pred i ih =>
    rw [← sub_add_cancel (-(i : ℤ)) 1, stepRow_succ] at ih
    exact add_right_cancel ih

/- The product of the values of `f` along the row of `z`. -/
private def vertical (z : Deck) := ((stepRow f z.2.toAdd ^ z.1.toAdd) (0, 1)).2

/- The product along a row with its last factor split off. -/
private theorem vertical_next (z : Deck) : vertical f (z * pos a) = f z * vertical f z := by
  obtain ⟨i, j⟩ := z
  rw [pos_a]
  change ((stepRow f (j.toAdd + 0) ^ (i.toAdd + 1)) (0, 1)).2 = _
  rw [add_zero, stepRow_succ]
  change f (point ((stepRow f j.toAdd ^ i.toAdd) (0, 1)).1 j.toAdd) * _ = _
  rw [stepRow_fst]
  rfl

/- The weight of the edge from `z` in the direction of a generator. The edges in the direction of
the first generator have the trivial weight. -/
private def weight (i : Fin 2) (z : Deck) := if i = 0 then (1 : G) else vertical f z

/- The product of the weights along the path of a word from the point `z`. -/
private def scan (w : F) (z : Deck) : G := edgeRead (weight f) w z

/- The scan of a product. -/
private theorem scan_mul (u v : F) (z : Deck) :
    scan f (u * v) z = scan f u z * scan f v (z * pos u) := edgeRead_mul _ _ _ _

/- The scan of the trivial word. -/
private theorem scan_one (z : Deck) : scan f 1 z = 1 := edgeRead_one _ _

/- The scan of an inverse. -/
private theorem scan_inv (v : F) (z : Deck) :
    scan f v⁻¹ (z * pos v) = (scan f v z)⁻¹ := by
  rw [scan, edgeRead_inv, mul_inv_cancel_right]; rfl

/- The scan of a generator. -/
private theorem scan_of (i : Fin 2) (z : Deck) : scan f (FreeGroup.of i) z = weight f i z :=
  edgeRead_of _ _ _

private theorem scan_meridian (z : Deck) : scan f meridian z = f z := by
  have hm : meridian = (a * b) * (b * a)⁻¹ := by rw [mul_inv_rev]; rfl
  have hp : pos (a * b) = pos (b * a) := by rw [map_mul, map_mul, mul_comm]
  rw [hm, scan_mul, hp, scan_inv, scan_mul, scan_mul]
  simp only [a, b, scan_of, weight, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    mul_one, one_mul, vertical_next, mul_inv_cancel_right]

/- The scan of a conjugate of the commutator is conjugate to the value of `f` at its point. -/
private theorem scan_conj (w : F) :
    scan f (w * meridian * w⁻¹) 1 = scan f w 1 * f (pos w) * (scan f w 1)⁻¹ := by
  rw [scan_mul, scan_mul, map_mul, pos_c, mul_one, scan_inv, one_mul, scan_meridian]

/- The homomorphism on the free group with basis `ℤ²` that reads, through `j`, the scan of `f`. -/
private def decoder (j : K →* F) (hj : ∀ w, pos (j w) = 1) : K →* G :=
  MonoidHom.mk' (fun w => scan f (j w) 1) fun u v => by rw [map_mul, scan_mul, hj, mul_one]

/- The scan of a power is trivial if the scans of all its steps are. -/
private theorem scan_zpow (s : F) (z : Deck) (h : ∀ k : ℤ, scan f s (z * pos s ^ k) = 1) (n : ℤ) :
    scan f (s ^ n) z = 1 := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, scan_one]
  | succ n ih => rw [zpow_add_one, scan_mul, ih, one_mul, map_zpow, h]
  | pred n ih =>
    have e := scan_mul f (s ^ (-(n : ℤ) - 1)) s z
    rw [← zpow_add_one, sub_add_cancel, ih, map_zpow, h, mul_one] at e
    exact e.symm

/- The path up the column of the origin and then along a row meets no weight. -/
private theorem scan_comb (z : Deck) : scan f (b ^ z.2.toAdd * a ^ z.1.toAdd) 1 = 1 := by
  rw [scan_mul, scan_zpow f b, scan_zpow f a, mul_one]
  · exact fun k => scan_of f 0 _
  · intro k
    rw [scan_of, one_mul, pos_b, weight, ite_eq_right one_ne_zero, vertical, Prod.pow_fst]
    simp [point]

end Readings

private theorem meridian_ne_one : meridian ≠ 1 := by
  intro h
  have he := scan_meridian (fun _ => ofAdd (1 : ℤ)) 1
  rw [h, scan_one] at he
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrArg (fun z : Multiplicative ℤ => toAdd z) he)

-- Only the powers of the commutator commute with it.
public theorem commute_meridian {u : F} (hu : Commute u meridian) :
    u ∈ Subgroup.zpowers meridian := by
  obtain ⟨g, n, m, rfl, he⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hu
  have hm : m ≠ 0 := fun h => meridian_ne_one (by rw [he, h, zpow_zero])
  have hg : pos g = 1 := by
    apply (IsMulTorsionFree.zpow_eq_one_iff_left hm).mp
    rw [← map_zpow, ← he, pos_c]
  let f := fun _ : Deck => ofAdd (1 : ℤ)
  let ch : pos.ker →* Multiplicative ℤ := MonoidHom.mk'
    (fun z : pos.ker => scan f z.val 1) (fun x y => by
      rw [Subgroup.coe_mul, scan_mul, MonoidHom.mem_ker.mp x.property, mul_one])
  let t : pos.ker := ⟨g, MonoidHom.mem_ker.mpr hg⟩
  have hch : ch (t ^ m) = ofAdd (1 : ℤ) := by
    change scan f (g ^ m) 1 = _
    rw [← he, scan_meridian]
  rw [map_zpow] at hch
  have h₁ : m * toAdd (ch t) = 1 := by simpa [zsmul_eq_mul] using congrArg toAdd hch
  refine ⟨(toAdd (ch t)) * n, ?_⟩
  change meridian ^ (toAdd (ch t) * n) = g ^ n
  rw [he, ← zpow_mul, ← mul_assoc, h₁, one_mul]

-- The values of a homomorphism to a commutative group in terms of the abelianization.
public theorem abelian_read {G : Type} [CommGroup G] (h : F →* G) (w : F) :
    h w = h a ^ (pos w).1.toAdd * h b ^ (pos w).2.toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    fin_cases i
    · change h a = h a ^ (1 : ℤ) * h b ^ (0 : ℤ)
      simp
    · change h b = h a ^ (0 : ℤ) * h b ^ (1 : ℤ)
      simp
  | inv_of i ih => rw [map_inv, ih]; simp [mul_comm]
  | mul u v hu hv =>
    rw [map_mul, hu, hv, map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, toAdd_mul,
      zpow_add, zpow_add, mul_mul_mul_comm]

/- An endomorphism acts on the abelianization. -/
private theorem acts_on_pos (φ : F →* F) {x y : F} (h : pos x = pos y) :
    pos (φ x) = pos (φ y) := by
  have hx := abelian_read (pos.comp φ) x
  have hy := abelian_read (pos.comp φ) y
  rw [h] at hx
  exact hx.trans hy.symm

-- Two homomorphisms that agree on both generators are equal.
public theorem pair_unique {G : Type} [Group G] (f g : F →* G)
    (ha : f a = g a) (hb : f b = g b) : f = g := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact ha
  · exact hb

/-- The endomorphism with given images of the generators. -/
@[expose] public def pair (x y : F) : F →* F := FreeGroup.lift fun i => if i = 0 then x else y
-- The image of the first generator.
public theorem pair_a (x y : F) : pair x y a = x := by simp [pair, a]
-- The image of the second generator.
public theorem pair_b (x y : F) : pair x y b = y := by simp [pair, b]

/- The automorphism given by two endomorphisms that are mutually inverse on the generators. -/
private def pairAut (f g : F →* F) (fga : f (g a) = a) (fgb : f (g b) = b)
    (gfa : g (f a) = a) (gfb : g (f b) = b) : MulAut F :=
  MonoidHom.toMulEquiv f g (pair_unique _ _ gfa gfb) (pair_unique _ _ fga fgb)

/- The automorphism that fixes `a` and sends `b` to `b * a ^ k`. -/
private def alongA (k : ℤ) : MulAut F :=
  pairAut (pair a (b * a ^ k)) (pair a (b * a ^ (-k)))
    (by simp [pair_a]) (by simp [pair_a, pair_b])
    (by simp [pair_a]) (by simp [pair_a, pair_b])

/- The automorphism that sends `a` to `a * b ^ k` and fixes `b`. -/
private def alongB (k : ℤ) : MulAut F :=
  pairAut (pair (a * b ^ k) b) (pair (a * b ^ (-k)) b)
    (by simp [pair_a, pair_b]) (by simp [pair_b])
    (by simp [pair_a, pair_b]) (by simp [pair_b])

/- The automorphism that fixes `a` and inverts `b`. -/
private def flipB : MulAut F :=
  pairAut (pair a b⁻¹) (pair a b⁻¹) (by simp [pair_a]) (by simp [pair_b])
    (by simp [pair_a]) (by simp [pair_b])

/- The automorphism that turns `ℤ²` by a quarter and fixes the commutator. -/
private def quarter : MulAut F :=
  pairAut (pair (a * b * a⁻¹) a⁻¹) (pair b⁻¹ (b * a * b⁻¹))
    (by simp [pair_a, pair_b]) (by simp [pair_a, pair_b]; group)
    (by simp [pair_a, pair_b]; group) (by simp [pair_a, pair_b])

/- The image of `a` under `alongA`. -/
private theorem alongA_a (k : ℤ) : alongA k a = a := by rfl
/- The image of `b` under `alongA`. -/
private theorem alongA_b (k : ℤ) : alongA k b = b * a ^ k := pair_b _ _
/- The image of `a` under `alongB`. -/
private theorem alongB_a (k : ℤ) : alongB k a = a * b ^ k := pair_a _ _
/- The image of `b` under `alongB`. -/
private theorem alongB_b (k : ℤ) : alongB k b = b := rfl
/- The image of `a` under `flipB`. -/
private theorem flipB_a : flipB a = a := by rfl
/- The image of `b` under `flipB`. -/
private theorem flipB_b : flipB b = b⁻¹ := by rfl
private theorem quarter_a : quarter a = meridian * b := by
  have h : quarter a = a * b * a⁻¹ := rfl
  rw [h, meridian, inv_mul_cancel_right]
private theorem quarter_b : quarter b = a⁻¹ := rfl

/- The automorphism `alongA k` fixes the meridian. -/
private theorem alongA_c (k : ℤ) : alongA k meridian = meridian := by
  simp only [c_eq, map_mul, map_inv, alongA_a, alongA_b]
  group

/- The automorphism `alongB k` fixes the meridian. -/
private theorem alongB_c (k : ℤ) : alongB k meridian = meridian := by
  simp only [c_eq, map_mul, map_inv, alongB_a, alongB_b]
  group

private theorem flipB_c : flipB meridian = b⁻¹ * meridian⁻¹ * b := by
  simp only [c_eq, map_mul, map_inv, flipB_a, flipB_b]; group

private theorem quarter_c : quarter meridian = meridian := by
  simp only [c_eq, map_mul, map_inv, quarter_a, quarter_b]
  group

private theorem tilt_negative : ¬ IsConj meridian meridian⁻¹ := by
  intro h
  obtain ⟨g, he⟩ := isConj_iff.mp h
  let f := fun _ : Deck => ofAdd (1 : ℤ)
  have h1 := scan_conj f g
  rw [he] at h1
  have h2 := scan_inv f meridian (1 : Deck)
  rw [pos_c, one_mul, scan_meridian] at h2
  rw [h2] at h1
  have h3 := congrArg toAdd h1
  simp [f] at h3

/- An automorphism that fixes the point of `a` is, up to an inner automorphism, `alongA k` or its
composition with `flipB`. -/
private theorem vertical_form (φ : MulAut F) (ha : pos (φ a) = pos a) :
    ∃ (u : F) (k : ℤ), φ = MulAut.conj u * alongA k ∨
      φ = MulAut.conj u * (flipB * alongA k) := by
  let k := (pos (φ b)).1.toAdd
  let l := (pos (φ b)).2.toAdd
  have hl : l ∣ (1 : ℤ) := by
    obtain ⟨w, hw⟩ := φ.surjective b
    have e := abelian_read (pos.comp φ.toMonoidHom) w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw, ha, pos_a, pos_b] at e
    have h := congrArg (fun z : Deck => toAdd z.2) e
    change 1 = toAdd ((ofAdd (0 : ℤ)) ^ (pos w).1.toAdd * (pos (φ b)).2 ^ (pos w).2.toAdd) at h
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_zero, zero_add] at h
    exact ⟨(pos w).2.toAdd, h.trans (mul_comm _ _)⟩
  have hp : pos (φ b) = point k l := rfl
  have hl' : l = 1 ∨ l = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hl)
  rcases hl' with h | h
  · rw [h] at hp
    have e : pos.comp φ.toMonoidHom = pos.comp (alongA k).toMonoidHom := by
      apply pair_unique
      · exact ha.trans (congrArg pos (alongA_a _).symm)
      · change pos (φ b) = pos (alongA k b)
        rw [hp, alongA_b, map_mul, pos_b, map_zpow, pos_a]
        apply Prod.ext <;> apply toAdd.injective <;> simp [point]
    obtain ⟨u, hu⟩ := nielsen φ (alongA k) (DFunLike.congr_fun e)
    exact ⟨u, k, .inl hu⟩
  · rw [h] at hp
    have e : pos.comp φ.toMonoidHom = pos.comp (flipB * alongA k).toMonoidHom := by
      apply pair_unique
      · simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply, alongA_a,
          flipB_a] using ha
      · change pos (φ b) = pos (flipB (alongA k b))
        rw [hp, alongA_b, map_mul, map_zpow, flipB_a, flipB_b, map_mul, map_inv, map_zpow,
          pos_a, pos_b]
        apply Prod.ext <;> apply toAdd.injective <;> simp [point]
    obtain ⟨u, hu⟩ := nielsen φ (flipB * alongA k) (DFunLike.congr_fun e)
    exact ⟨u, k, .inr hu⟩

private theorem vertical_stabilizer (φ : MulAut F) (hc : φ meridian = meridian)
    (ha : pos (φ a) = pos a) :
    ∃ m k : ℤ, φ = MulAut.conj (meridian ^ m) * alongA k := by
  obtain ⟨u, k, hu | hu⟩ := vertical_form φ ha
  · rw [hu, MulAut.mul_apply, alongA_c, MulAut.conj_apply] at hc
    obtain ⟨m, rfl⟩ := commute_meridian (show Commute u meridian from mul_inv_eq_iff_eq_mul.mp hc)
    exact ⟨m, k, hu⟩
  · rw [hu, MulAut.mul_apply, MulAut.mul_apply, alongA_c, flipB_c, MulAut.conj_apply] at hc
    have he : IsConj meridian⁻¹ meridian :=
      isConj_iff.mpr ⟨u * b⁻¹, (by group : u * b⁻¹ * meridian⁻¹ * (u * b⁻¹)⁻¹ =
        u * (b⁻¹ * meridian⁻¹ * b) * u⁻¹).trans hc⟩
    exact (tilt_negative he.symm).elim

private theorem vertical_fixes (φ : MulAut F) (hc : φ meridian = meridian)
    (ha : pos (φ a) = pos a) : ∃ m : ℤ, φ a = meridian ^ m * a * (meridian ^ m)⁻¹ := by
  obtain ⟨m, k, h⟩ := vertical_stabilizer φ hc ha
  exact ⟨m, by rw [h, MulAut.mul_apply, alongA_a, MulAut.conj_apply]⟩

/- The element is a nonnegative power of the image of `a` under an automorphism that fixes the
commutator. -/
private def Ray (u : F) := ∃ (γ : MulAut F) (n : ℕ), γ meridian = meridian ∧ u = γ a ^ n

private theorem Ray.map {u : F} (hu : Ray u) {φ : MulAut F} (hφ : φ meridian = meridian) :
    Ray (φ u) := by
  obtain ⟨γ, n, h, rfl⟩ := hu
  exact ⟨φ * γ, n, by rw [MulAut.mul_apply, h, hφ], map_pow ..⟩

private theorem ray_length {γ δ : MulAut F} {n m : ℕ}
    (he : pos (γ a ^ n) = pos (δ a ^ m)) : (n : ℤ) ∣ (m : ℤ) := by
  have e := acts_on_pos δ⁻¹.toMonoidHom he
  simp only [MulEquiv.coe_toMonoidHom, map_pow, MulAut.inv_apply_self, pos_a] at e
  have h := congrArg (fun z : Deck => toAdd z.1) e
  simp only [Prod.pow_fst, toAdd_pow, point, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h
  exact ⟨_, h.symm⟩

/- If powers with the same positive exponent of the images of `a` under two automorphisms lie over
the same point, so do these images. -/
private theorem ray_base {γ δ : MulAut F} {n : ℕ} (hn : 0 < n)
    (he : pos (γ a ^ n) = pos (δ a ^ n)) : pos ((δ⁻¹ * γ) a) = pos a := by
  have h := acts_on_pos δ⁻¹.toMonoidHom he
  simp only [MulEquiv.coe_toMonoidHom, map_pow, MulAut.inv_apply_self] at h
  rw [MulAut.mul_apply]
  exact pow_left_injective hn.ne' h

private theorem ray_congr {u v : F} (hu : Ray u) (hv : Ray v) (h : pos u = pos v) :
    ∃ k : ℤ, u = meridian ^ k * v * (meridian ^ k)⁻¹ := by
  obtain ⟨γ, n, hc, rfl⟩ := hu
  obtain ⟨δ, m, hd, rfl⟩ := hv
  have hm : n = m := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp (ray_length h))
    (Int.natCast_dvd_natCast.mp (ray_length h.symm))
  subst m
  rcases n.eq_zero_or_pos with hn | hn
  · exact ⟨0, by simp [hn]⟩
  have hfix : (δ⁻¹ * γ) meridian = meridian := by
    rw [MulAut.mul_apply, hc]
    exact (show δ⁻¹ meridian = meridian by
      apply δ.injective
      rw [MulAut.apply_inv_self, hd])
  obtain ⟨k, hk⟩ := vertical_fixes _ hfix (ray_base hn h)
  have he := congrArg δ hk
  rw [MulAut.mul_apply, MulAut.apply_inv_self, map_mul, map_mul, map_inv, map_zpow, hd] at he
  exact ⟨k, by rw [he, conj_pow]⟩

/-- The conjugate of the commutator by `w`. -/
@[expose] public def loopAt (w : F) := w * meridian * w⁻¹

private theorem loop_change {H : Subgroup F} {v w : F} (hv : loopAt v ∈ H)
    (h : w * v⁻¹ ∈ H) : loopAt w ∈ H := by
  have he : loopAt w = w * v⁻¹ * loopAt v * (w * v⁻¹)⁻¹ := by unfold loopAt; group
  rw [he]
  exact H.mul_mem (H.mul_mem h hv) (H.inv_mem h)

private theorem ray_all {H : Subgroup F} (hc : meridian ∈ H)
    (hs : ∀ i, ∃ v, Ray v ∧ pos v = i ∧ loopAt v ∈ H) {u : F} (hu : Ray u) : loopAt u ∈ H := by
  obtain ⟨v, hv, he, hm⟩ := hs (pos u)
  obtain ⟨k, rfl⟩ := ray_congr hu hv he.symm
  have heq : loopAt (meridian ^ k * v * (meridian ^ k)⁻¹) =
      meridian ^ k * loopAt v * (meridian ^ k)⁻¹ := by unfold loopAt; group
  rw [heq]
  exact H.mul_mem (H.mul_mem (H.zpow_mem hc k) hm) (H.inv_mem (H.zpow_mem hc k))

/- Words that walk from the origin by steps east and north, ending over the point `(i, j)`. -/
private inductive Up : ℕ → ℕ → F → Prop
  | origin : Up 0 0 1
  | east {i j v} : Up i j v → Up (i + 1) j (v * a)
  | north {i j v} : Up i j v → Up i (j + 1) (v * b)

private theorem Up.pos_eq {i j : ℕ} {v : F} (h : Up i j v) : pos v = point i j := by
  induction h with
  | origin => rw [map_one]; rfl
  | east _ ih => rw [map_mul, ih, pos_a, pnt_mul, add_zero, Nat.cast_add, Nat.cast_one]
  | north _ ih => rw [map_mul, ih, pos_b, pnt_mul, add_zero, Nat.cast_add, Nat.cast_one]

private theorem Up.shearA {i j : ℕ} {v : F} (h : Up i j v) :
    Up (i + j) j (alongA 1 v) := by
  induction h with
  | origin => rw [map_one]; exact .origin
  | east _ ih => rw [map_mul, alongA_a, Nat.add_right_comm]; exact ih.east
  | north _ ih => rw [map_mul, alongA_b, zpow_one, ← mul_assoc]; exact ih.north.east

private theorem Up.shearB {i j : ℕ} {v : F} (h : Up i j v) :
    Up i (j + i) (alongB 1 v) := by
  induction h with
  | origin => rw [map_one]; exact .origin
  | east _ ih => rw [map_mul, alongB_a, zpow_one, ← mul_assoc]; exact ih.east.north
  | north _ ih => rw [map_mul, alongB_b, Nat.add_right_comm]; exact ih.north

private theorem Up.axis (i : ℕ) : Up i 0 (a ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact .origin
  | succ i ih => rw [pow_succ]; exact ih.east

private theorem positive_ray (i j : ℕ) (hi : 0 < i) : ∃ u : F, Up i j u ∧ Ray u := by
  by_cases hj : j = 0
  · subst j; exact ⟨_, Up.axis i, 1, i, rfl, rfl⟩
  rcases lt_or_ge j i with h | h
  · obtain ⟨u, hu, hr⟩ := positive_ray (i - j) j (by omega)
    exact ⟨_, by simpa [Nat.sub_add_cancel h.le] using hu.shearA, hr.map (alongA_c 1)⟩
  · obtain ⟨u, hu, hr⟩ := positive_ray i (j - i) hi
    exact ⟨_, by simpa [Nat.sub_add_cancel h] using hu.shearB, hr.map (alongB_c 1)⟩
termination_by i + j

/- The subgroup generated by the conjugates of the commutator by rays. -/
private def hull : Subgroup F := Subgroup.closure {z | ∃ u, Ray u ∧ z = loopAt u}

private theorem hull_ray {v : F} (hv : Ray v) : loopAt v ∈ hull :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

private theorem hull_stable {φ : MulAut F} (hφ : φ meridian = meridian)
    {w : F} (hw : loopAt w ∈ hull) : loopAt (φ w) ∈ hull := by
  have he : hull ≤ hull.comap φ.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, hv, rfl⟩
    change φ (loopAt v) ∈ hull
    rw [loopAt, map_mul, map_mul, map_inv, hφ]
    exact hull_ray (hv.map hφ)
  have hz : φ (loopAt w) ∈ hull := he hw
  simpa only [loopAt, map_mul, map_inv, hφ] using hz

private theorem hull_axis (i : ℕ) : loopAt (a ^ i) ∈ hull := hull_ray ⟨1, i, rfl, rfl⟩

private theorem strip_power (v w : F) (c : F) (hc : c = meridian ∨ c = meridian⁻¹) (n : ℕ)
    (h : ∀ i < n, loopAt (v * w ^ i) ∈ hull) :
    v * (c * w) ^ n * (v * w ^ n)⁻¹ ∈ hull := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih fun i hi => h i (by omega)
    have h₁ : v * w ^ n * c * (v * w ^ n)⁻¹ ∈ hull := by
      rcases hc with rfl | rfl
      · exact h n (by omega)
      · simpa [loopAt, mul_assoc] using hull.inv_mem (h n (by omega))
    rw [pow_succ, pow_succ, show v * ((c * w) ^ n * (c * w)) * (v * (w ^ n * w))⁻¹ =
      v * (c * w) ^ n * (v * w ^ n)⁻¹ * (v * w ^ n * c * (v * w ^ n)⁻¹) by group]
    exact hull.mul_mem h₀ h₁

private theorem north_axis (j : ℕ) : loopAt (b ^ j) ∈ hull := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hp := hull_stable quarter_c (hull_axis j)
    rw [map_pow, quarter_a] at hp
    apply loop_change hp
    apply inv_mem_iff.mp
    simpa using strip_power 1 b meridian (.inl rfl) j (by simpa using ih)

private theorem step_swap (i j : ℕ)
    (h : ∀ n < j, loopAt (a ^ i * b ^ n) ∈ hull) :
    (a ^ i * b ^ j * a) * (a ^ (i + 1) * b ^ j)⁻¹ ∈ hull := by
  induction j with
  | zero => simp [pow_succ]
  | succ j ih =>
    have hp := ih (fun n hn => h n (by omega))
    have h₁ := hull.inv_mem (h j (by omega))
    have he : a ^ i * b ^ (j + 1) * a * (a ^ (i + 1) * b ^ (j + 1))⁻¹ =
        (loopAt (a ^ i * b ^ j))⁻¹ * (a ^ i * b ^ j * a * (a ^ (i + 1) * b ^ j)⁻¹) := by
      rw [loopAt, c_eq, pow_succ b]; group
    rw [he]
    exact hull.mul_mem h₁ hp

private theorem Up.sort {i j : ℕ} {v : F} (hv : Up i j v)
    (h : ∀ k l, k + l < i + j → loopAt (a ^ k * b ^ l) ∈ hull) :
    v * (a ^ i * b ^ j)⁻¹ ∈ hull := by
  induction hv with
  | origin => simp
  | @east i j v _ ih =>
    have hh := hull.mul_mem (ih fun k l hl => h k l (by omega))
      (step_swap i j (fun n hn => h i n (by omega)))
    simpa [mul_assoc] using hh
  | @north i j v _ ih =>
    simpa [pow_succ, mul_assoc] using ih fun k l hl => h k l (by omega)

private theorem northeast (i j : ℕ) : loopAt (a ^ i * b ^ j) ∈ hull := by
  by_cases hi : i = 0
  · simpa [hi] using north_axis j
  obtain ⟨u, hu, hr⟩ := positive_ray i j (by omega)
  apply loop_change (hull_ray hr)
  apply inv_mem_iff.mp
  rw [mul_inv_rev, inv_inv]
  exact hu.sort fun k l _ => northeast k l
termination_by i + j

private theorem strip_left (v w : F) (c : F) (hc : c = meridian ∨ c = meridian⁻¹)
    (h : ∀ n : ℕ, loopAt (v * (c * w) ^ n) ∈ hull) (n : ℕ) : loopAt (v * w ^ n) ∈ hull := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply loop_change (h n)
    apply inv_mem_iff.mp
    rw [mul_inv_rev, inv_inv]
    exact strip_power v w c hc n ih

private theorem strip_prefix (w c : F) (hc : c = meridian ∨ c = meridian⁻¹)
    (h : ∀ n : ℕ, loopAt (w ^ n) ∈ hull) (n : ℕ) (u : F)
    (hu : loopAt ((c * w) ^ n * u) ∈ hull) : loopAt (w ^ n * u) ∈ hull := by
  apply loop_change hu
  apply inv_mem_iff.mp
  rw [mul_inv_rev, inv_inv]
  have he : (c * w) ^ n * u * (w ^ n * u)⁻¹ = (c * w) ^ n * (w ^ n)⁻¹ := by group
  rw [he]
  simpa using strip_power 1 w c hc n (by simp [h])

private theorem swapped (j i : ℕ) : loopAt (b ^ j * a ^ i) ∈ hull := by
  have hv : Up i j (b ^ j * a ^ i) := by
    induction i with
    | zero =>
      rw [pow_zero, mul_one]
      induction j with
      | zero => rw [pow_zero]; exact .origin
      | succ j ih => rw [pow_succ]; exact ih.north
    | succ i ih => rw [pow_succ, ← mul_assoc]; exact ih.east
  exact loop_change (northeast i j) (hv.sort (fun x y _ => northeast x y))

private theorem northwest (i j : ℕ) : loopAt ((a⁻¹) ^ i * b ^ j) ∈ hull := by
  refine strip_left _ _ meridian (.inl rfl) ?_ j
  intro n
  have hp := hull_stable quarter_c (swapped i n)
  rwa [map_mul, map_pow, map_pow, quarter_a, quarter_b] at hp

private theorem southeast (i j : ℕ) : loopAt (a ^ i * (b⁻¹) ^ j) ∈ hull := by
  apply strip_prefix a meridian⁻¹ (.inr rfl) hull_axis
  have h₀ : quarter⁻¹ meridian = meridian := by
    apply quarter.injective; rw [MulAut.apply_inv_self, quarter_c]
  have h₁ : quarter⁻¹ a = b⁻¹ := by
    apply quarter.injective; rw [MulAut.apply_inv_self, map_inv, quarter_b, inv_inv]
  have h₂ : quarter⁻¹ b = meridian⁻¹ * a := by
    apply quarter.injective
    rw [MulAut.apply_inv_self, map_mul, map_inv, quarter_c, quarter_a, inv_mul_cancel_left]
  have hp := hull_stable h₀ (swapped i j)
  rwa [map_mul, map_pow, map_pow, h₁, h₂] at hp

private theorem southwest (i j : ℕ) : loopAt ((a⁻¹) ^ i * (b⁻¹) ^ j) ∈ hull := by
  have h (n : ℕ) : loopAt ((a⁻¹) ^ i * (b⁻¹ * meridian⁻¹) ^ n) ∈ hull := by
    apply strip_prefix a⁻¹ meridian (.inl rfl) (fun k => by simpa using northwest k 0)
    have hp := hull_stable quarter_c (hull_stable quarter_c (northeast i n))
    simp only [map_mul, map_pow, map_inv, quarter_a, quarter_b, quarter_c, mul_inv_rev] at hp
    exact hp
  cases j with
  | zero => simpa using h 0
  | succ k =>
    rw [pow_succ', ← mul_assoc]
    apply strip_left _ _ meridian⁻¹ (.inr rfl)
    intro n
    convert h (n + 1) using 1
    rw [pow_succ, ← mul_assoc ((b⁻¹ * meridian⁻¹) ^ n), mul_pow_mul]
    unfold loopAt
    group

private theorem integer_hull (i j : ℤ) : loopAt (a ^ i * b ^ j) ∈ hull := by
  cases i <;> cases j <;> simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc,
    ← inv_pow] <;> first | apply northeast | apply northwest | apply southeast | apply southwest

/-- The standard element over a point. -/
@[expose] public def strand (z : Deck) := a ^ z.1.toAdd * b ^ z.2.toAdd

private theorem strand_one : strand 1 = 1 := by simp [strand]

-- The standard element lies over its point.
public theorem pos_strand (z : Deck) : pos (strand z) = z := by
  rw [strand, map_mul, map_zpow, map_zpow, pos_a, pos_b]
  apply Prod.ext <;> apply toAdd.injective <;> simp [point]

-- An endomorphism of `ℤ²` in coordinates.
public theorem deck_formula (A : Deck →* Deck) (i j : ℤ) : A (point i j) =
    point ((A (point 1 0)).1.toAdd * i + (A (point 0 1)).1.toAdd * j)
      ((A (point 1 0)).2.toAdd * i + (A (point 0 1)).2.toAdd * j) := by
  have h := abelian_read (A.comp pos) (strand (point i j))
  simp only [MonoidHom.comp_apply, pos_strand, pos_a, pos_b] at h
  rw [h]
  apply Prod.ext <;> apply toAdd.injective <;> simp [point, mul_comm, add_comm]

private theorem bridge_a (i j : ℤ) : a ^ i * b ^ j * a * (a ^ (i + 1) * b ^ j)⁻¹ ∈ hull := by
  let E (k : ℤ) := a ^ i * b ^ k * a * (a ^ (i + 1) * b ^ k)⁻¹
  have step (k : ℤ) : E (k + 1) ∈ hull ↔ E k ∈ hull := by
    have he : E (k + 1) = (loopAt (a ^ i * b ^ k))⁻¹ * E k := by
      unfold E loopAt
      rw [c_eq, zpow_add, zpow_one]; group
    rw [he, hull.mul_mem_cancel_left (hull.inv_mem (integer_hull i k))]
  change E j ∈ hull
  induction j using Int.induction_on with
  | zero => simp [E, zpow_add]
  | succ k ih => exact (step _).mpr ih
  | pred k ih => exact (step _).mp (by rwa [sub_add_cancel])

private theorem bridge (w : F) (z : Deck) : strand z * w * (strand (z * pos w))⁻¹ ∈ hull := by
  induction w using FreeGroup.induction_on generalizing z with
  | one => simp
  | of i =>
    fin_cases i
    · change strand z * a * (strand (z * pos a))⁻¹ ∈ hull
      rw [pos_a]
      simpa [strand, point] using bridge_a z.1.toAdd z.2.toAdd
    · change strand z * b * (strand (z * pos b))⁻¹ ∈ hull
      simp [pos_b, strand, point, zpow_add, mul_assoc]
  | inv_of i ih =>
    have h := hull.inv_mem (ih (z * (pos (FreeGroup.of i))⁻¹))
    simpa [mul_assoc] using h
  | mul u v hu hv =>
    have h := hull.mul_mem (hu z) (hv (z * pos u))
    simpa [mul_assoc] using h

/- The conjugates of the commutator by rays generate the kernel of the abelianization. -/
private theorem hull_plane : hull = pos.ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u, _, rfl⟩
    change pos (loopAt u) = 1
    rw [loopAt, map_mul, map_mul, pos_c, map_inv, mul_one, mul_inv_cancel]
  · intro w hw
    simpa [MonoidHom.mem_ker.mp hw, strand_one] using bridge w 1

/- A surjective endomorphism of a free group that sends every letter to a conjugate of itself is
injective: after the letters that do not occur in one word are projected away, it induces a
surjective endomorphism in finite rank. -/
private theorem injective_of_conjugates {I : Type} (u : FreeGroup I →* FreeGroup I)
    (hu : ∀ i, ∃ g, u (FreeGroup.of i) = g * FreeGroup.of i * g⁻¹) (hs : Function.Surjective u) :
    Function.Injective u := by
  classical
  refine (injective_iff_map_eq_one u).mpr fun w hw => ?_
  let T := (w.toWord.map Prod.fst).toFinset
  let ι : FreeGroup T →* FreeGroup I := FreeGroup.map (↑)
  let π : FreeGroup I →* FreeGroup T :=
    FreeGroup.lift fun i => if h : i ∈ T then FreeGroup.of ⟨i, h⟩ else 1
  have hπ (x : FreeGroup T) : π (ι x) = x := by
    have h : π.comp ι = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by simp [π, ι]
    exact DFunLike.congr_fun h x
  have hw' : ι (π w) = w := by
    have h (L : List (I × Bool)) (hL : ∀ x ∈ L, x.1 ∈ T) :
        ι (π (FreeGroup.mk L)) = FreeGroup.mk L := by
      induction L with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons x L ih =>
        have hx : ι (π (FreeGroup.of x.1)) = FreeGroup.of x.1 := by
          simp [π, ι, hL x List.mem_cons_self]
        rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul,
          ih fun y hy => hL y (List.mem_cons_of_mem _ hy)]
        rcases x with ⟨i, _ | _⟩
        · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv, hx]
        · exact congrArg (· * _) hx
    have h' := h w.toWord fun x hx => List.mem_toFinset.mpr (List.mem_map_of_mem hx)
    rwa [FreeGroup.mk_toWord] at h'
  have hc : π.comp u = (π.comp (u.comp ι)).comp π := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    obtain ⟨g, hg⟩ := hu i
    by_cases h : i ∈ T
    · simp [π, ι, h]
    · simp [π, h, hg]
  have hv : Function.Surjective (π.comp (u.comp ι)) := fun y => by
    obtain ⟨x, hx⟩ := hs (ι y)
    exact ⟨π x, by rw [← MonoidHom.comp_apply, ← hc, MonoidHom.comp_apply, hx, hπ]⟩
  have h1 : π w = 1 :=
    (IsFreeGroup.injective_of_surjective_of_fg_and_shift_not_injective.1 _ _ hv).1 (by
      rw [← MonoidHom.comp_apply, ← hc, MonoidHom.comp_apply, hw, map_one, map_one])
  rw [← hw', h1, map_one]

-- Loops around the squares of the grid, one for each square, that generate the kernel of the
-- abelianization form a basis of it.
public theorem basis_of_generates {j : K →* F}
    (hj : ∀ i, ∃ g, pos g = i ∧ j (FreeGroup.of i) = g * meridian * g⁻¹)
    (hr : pos.ker ≤ j.range) : Function.Injective j ∧ j.range = pos.ker := by
  have h0 (w : K) : pos (j w) = 1 := by
    have h : pos.comp j = 1 := by
      apply FreeGroup.ext_hom
      intro i
      obtain ⟨g, _, hg⟩ := hj i
      rw [MonoidHom.comp_apply, hg, map_mul, map_mul, pos_c, map_inv, mul_one, mul_inv_cancel]
      rfl
    exact DFunLike.congr_fun h w
  have hu : Function.Injective (decoder FreeGroup.of j h0) := by
    apply injective_of_conjugates
    · intro i
      obtain ⟨g, hg, he⟩ := hj i
      exact ⟨_, (congrArg (scan FreeGroup.of · 1) he).trans (by rw [scan_conj, hg])⟩
    · rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      let e := b ^ i.2.toAdd * a ^ i.1.toAdd
      have he : pos e = i := by
        rw [map_mul, map_zpow, map_zpow, pos_a, pos_b]
        apply Prod.ext <;> apply toAdd.injective <;> simp [point]
      obtain ⟨w, hw⟩ := hr (show e * meridian * e⁻¹ ∈ pos.ker by
        rw [MonoidHom.mem_ker, map_mul, map_mul, pos_c, map_inv, mul_one, mul_inv_cancel])
      refine ⟨w, (congrArg (scan FreeGroup.of · 1) hw).trans ?_⟩
      rw [scan_conj, he, scan_comb, one_mul, inv_one, mul_one]
  refine ⟨fun x y h => hu (congrArg (scan FreeGroup.of · 1) h), le_antisymm ?_ hr⟩
  rintro _ ⟨w, rfl⟩
  exact h0 w

private theorem hull_basis {j : K →* F}
    (hj : ∀ i, ∃ v, Ray v ∧ pos v = i ∧ j (FreeGroup.of i) = loopAt v) :
    Function.Injective j ∧ j.range = pos.ker := by
  refine basis_of_generates (fun i => ?_) ?_
  · obtain ⟨v, _, hp, he⟩ := hj i
    exact ⟨v, hp, he⟩
  have h1 : meridian ∈ j.range := by
    obtain ⟨v, hr, hp, he⟩ := hj 1
    obtain ⟨k, h⟩ := ray_congr hr (v := 1) ⟨1, 0, rfl, by simp⟩ (by rw [map_one, hp])
    simp only [mul_one, mul_inv_cancel] at h
    exact ⟨_, he.trans (by simp [h, loopAt])⟩
  rw [← hull_plane]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v, hv, rfl⟩
  apply ray_all h1 _ hv
  intro i
  obtain ⟨w, hr, hp, he⟩ := hj i
  exact ⟨w, hr, hp, _, he⟩

private theorem pos_quarter {w : F} {i j : ℤ} (hw : pos w = point i j) :
    pos (quarter w) = point (-j) i := by
  have h := abelian_read (pos.comp quarter.toMonoidHom) w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, quarter_a, quarter_b,
    map_mul, pos_c, one_mul, map_inv, pos_a, pos_b, hw] at h
  rw [h]
  apply Prod.ext <;> apply toAdd.injective <;> simp [point]

private theorem ray_ne (i j : ℤ) (hi : 0 < i) (hj : 0 ≤ j) : ∃ u, Ray u ∧ pos u = point i j := by
  obtain ⟨u, hu, hr⟩ := positive_ray i.toNat j.toNat (by omega)
  exact ⟨u, hr, by rw [hu.pos_eq, Int.toNat_of_nonneg hi.le, Int.toNat_of_nonneg hj]⟩

/- There is a ray over every point. -/
private theorem ray_exists (z : Deck) : ∃ u, Ray u ∧ pos u = z := by
  let i := z.1.toAdd
  let j := z.2.toAdd
  change ∃ u, Ray u ∧ pos u = point i j
  by_cases h : 0 < i ∧ 0 ≤ j
  · exact ray_ne _ _ h.1 h.2
  by_cases h₁ : 0 < j ∧ i ≤ 0
  · obtain ⟨u, hu, he⟩ := ray_ne j (-i) h₁.1 (by omega)
    exact ⟨_, hu.map quarter_c, by simpa using pos_quarter he⟩
  by_cases h₂ : i < 0 ∧ j ≤ 0
  · obtain ⟨u, hu, he⟩ := ray_ne (-i) (-j) (by omega) (by omega)
    exact ⟨_, (hu.map quarter_c).map quarter_c, by simpa using pos_quarter (pos_quarter he)⟩
  by_cases h₃ : j < 0 ∧ 0 ≤ i
  · obtain ⟨u, hu, he⟩ := ray_ne (-j) i (by omega) h₃.2
    exact ⟨_, ((hu.map quarter_c).map quarter_c).map quarter_c,
      by simpa using pos_quarter (pos_quarter (pos_quarter he))⟩
  exact ⟨1, ⟨1, 0, rfl, by simp⟩, by rw [show i = 0 by omega, show j = 0 by omega, map_one]; rfl⟩

-- The integral powers of `φ` act on the abelianization through the powers of `A`.
public theorem pos_zpow {φ : MulAut F} {A : MulAut Deck} (h : ∀ w, pos (φ w) = A (pos w))
    (m : ℤ) (w : F) : pos ((φ ^ m) w) = (A ^ m) (pos w) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, MulAut.mul_apply, MulAut.mul_apply,
      h, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      MulAut.mul_apply, MulAut.mul_apply]
    apply A.injective
    rw [← h, MulAut.apply_inv_self, MulAut.apply_inv_self, ih]

/- If `A` has no nonzero periodic vectors, the points of the orbit of a nonzero vector are
distinct. -/
private theorem no_period {A : MulAut Deck}
    (ha : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1)
    {z : Deck} (hz : z ≠ 1) {i j : ℤ} (h : (A ^ i) z = (A ^ j) z) : i = j := by
  have le {i j : ℤ} (h : (A ^ i) z = (A ^ j) z) : i ≤ j := by
    by_contra! hlt
    apply hz
    apply ha (i - j).toNat (by omega) z
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_eq_neg_add, zpow_add,
      zpow_neg, MulAut.mul_apply, h, MulAut.inv_apply_self]
  exact le_antisymm (le h) (le h.symm)

private theorem ray_zero {w : F} (hw : Ray w) (h : pos w = 1) : w = 1 := by
  obtain ⟨k, hk⟩ := ray_congr hw (v := 1) ⟨1, 0, rfl, by simp⟩ (by rw [map_one, h])
  simpa using hk

private theorem rotated_rays {φ : MulAut F} {A : MulAut Deck}
    (h : ∀ w, pos (φ w) = A (pos w)) (hc : φ meridian = meridian)
    (ha : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1) :
    ∃ r : Deck → F, (∀ i, Ray (r i)) ∧ (∀ i, pos (r i) = i) ∧ ∀ i, φ (r i) = r (A i) := by
  classical
  let O (i : Deck) := Set.range fun m : ℤ => (A ^ m) i
  have oi (i : Deck) : i ∈ O i := ⟨0, by simp⟩
  have eo (i : Deck) : O (A i) = O i := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by simp only [zpow_add, zpow_one, MulAut.mul_apply]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n - 1, by simp only [zpow_sub, zpow_one, MulAut.mul_apply, MulAut.inv_apply_self]⟩
  let t (i : Deck) := (show (O i).Nonempty from ⟨i, oi i⟩).choose
  have ht (i : Deck) : t (A i) = t i := by unfold t; congr 1; rw [eo]
  choose n hn using fun i => show ∃ m : ℤ, (A ^ m) i = t i from
    (show (O i).Nonempty from ⟨i, oi i⟩).choose_spec
  choose s hs he using ray_exists
  let r (i : Deck) := (φ ^ (-n i)) (s (t i))
  have hr (i : Deck) : Ray (r i) := (hs _).map (by
    exact (show ∀ k : ℤ, (φ ^ k) meridian = meridian by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, MulAut.mul_apply, hc, ih]
      | pred k ih =>
        have hi : φ⁻¹ meridian = meridian := by
          apply φ.injective; rw [MulAut.apply_inv_self, hc]
        rw [zpow_sub, zpow_one, MulAut.mul_apply, hi, ih]) _)
  have hp (i : Deck) : pos (r i) = i := by
    rw [show r i = _ from rfl, pos_zpow h, he, ← hn, zpow_neg, MulAut.inv_apply_self]
  refine ⟨r, hr, hp, fun i => ?_⟩
  by_cases hi : i = 1
  · subst i; rw [map_one, ray_zero (hr 1) (hp 1), map_one]
  have ht' : n (A i) + 1 = n i := by
    apply no_period ha hi
    rw [zpow_add, zpow_one, MulAut.mul_apply, hn, ht, hn]
  dsimp only [r]
  rw [ht, show -n (A i) = 1 + -n i by omega, zpow_add, zpow_one, MulAut.mul_apply]

/-- A basis of the kernel of the abelianization by conjugates of the commutator that `φ` permutes
through the linear map `A`. -/
public structure LinearBasis (φ : MulAut F) (A : MulAut Deck) where
  /-- The embedding of the free group on `ℤ²` onto the kernel of `pos`. -/
  j : K →* F
  inj : Function.Injective j
  plane : j.range = pos.ker
  basis : ∀ i, ∃ g, pos g = i ∧ j (FreeGroup.of i) = loopAt g
  equiv : ∀ w, φ (j w) = j (FreeGroup.map A w)

private theorem linear_basis {φ : MulAut F} {A : MulAut Deck}
    (h : ∀ w, pos (φ w) = A (pos w)) (hc : φ meridian = meridian)
    (ha : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1) :
    Nonempty (LinearBasis φ A) := by
  obtain ⟨r, hr, hp, he⟩ := rotated_rays h hc ha
  let j := FreeGroup.lift fun i => loopAt (r i)
  have hj (i : Deck) : j (FreeGroup.of i) = loopAt (r i) := FreeGroup.lift_apply_of
  have hb := hull_basis (j := j) fun i => ⟨_, hr i, hp i, hj i⟩
  refine ⟨j, hb.1, hb.2, fun i => ⟨_, hp i, hj i⟩, ?_⟩
  have hh : φ.toMonoidHom.comp j = j.comp (FreeGroup.map A) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hj, FreeGroup.map.of,
      loopAt, map_mul, map_inv, hc, he]
  exact DFunLike.congr_fun hh

private theorem fixed_sign {β : MulAut F}
    (h : β meridian = meridian ∨ β meridian = meridian⁻¹) : (β ^ 2) meridian = meridian := by
  rw [pow_two, MulAut.mul_apply]
  rcases h with h | h
  · rw [h, h]
  · rw [h, map_inv, h, inv_inv]

-- If an automorphism without nonzero periodic vectors fixes or inverts the commutator, its square
-- has a linear basis.
public theorem square_linear {γ : MulAut F} {A : MulAut Deck}
    (h : ∀ w, pos (γ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (ha : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1) :
    Nonempty (LinearBasis (γ ^ 2) (A ^ 2)) := by
  apply linear_basis _ (fixed_sign hc)
  · intro m hm z hz
    rw [← pow_mul] at hz
    exact ha _ (by positivity) _ hz
  · intro w
    rw [pow_two, pow_two, MulAut.mul_apply, MulAut.mul_apply, h, h]

private theorem normal_form (φ : MulAut F) :
    ∃ (u : F) (γ : MulAut F), φ = MulAut.conj u * γ ∧
      (γ meridian = meridian ∨ γ meridian = meridian⁻¹) := by
  obtain ⟨v, ⟨γ, n, hc, rfl⟩, he⟩ := ray_exists (pos (φ a))
  have hn := ray_length (γ := γ) (δ := φ) (n := n) (m := 1) (by simpa using he)
  have h1 : n = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hn)
  rw [h1, pow_one] at he
  have ha : pos ((γ⁻¹ * φ) a) = pos a := by
    have h := acts_on_pos γ⁻¹.toMonoidHom he.symm
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, MulAut.inv_apply_self] using h
  have ex : ∃ w, (γ⁻¹ * φ) meridian = w * meridian * w⁻¹ ∨
      (γ⁻¹ * φ) meridian = w * meridian⁻¹ * w⁻¹ := by
    obtain ⟨w, k, hw | hw⟩ := vertical_form (γ⁻¹ * φ) ha
    · exact ⟨w, Or.inl (by rw [hw, MulAut.mul_apply, alongA_c, MulAut.conj_apply])⟩
    · refine ⟨w * b⁻¹, Or.inr ?_⟩
      rw [hw, MulAut.mul_apply, MulAut.mul_apply, alongA_c, flipB_c, MulAut.conj_apply]; group
  obtain ⟨w, hw⟩ := ex
  let u := γ w
  refine ⟨u, (MulAut.conj u)⁻¹ * φ, by group, ?_⟩
  rw [← map_inv, MulAut.mul_apply, MulAut.conj_apply]
  rcases hw with hw | hw
  · left
    have e := congrArg γ hw
    rw [MulAut.mul_apply, MulAut.apply_inv_self, map_mul, map_mul, map_inv, hc] at e
    rw [e]; unfold u; group
  · right
    have e := congrArg γ hw
    rw [MulAut.mul_apply, MulAut.apply_inv_self, map_mul, map_mul, map_inv, map_inv, hc] at e
    rw [e]; unfold u; group

-- Up to an inner automorphism, an automorphism without nonzero periodic vectors fixes or inverts
-- the commutator.
public theorem normalized {β : MulAut F} (h : ExpandingPlane β) :
    ∃ γ, (∀ w, pos (β w) = pos (γ w)) ∧ ExpandingPlane γ ∧
      (γ meridian = meridian ∨ γ meridian = meridian⁻¹) := by
  obtain ⟨u, γ, hu, hc⟩ := normal_form β
  obtain ⟨A, he, ha⟩ := h
  have eq (w : F) : pos (β w) = pos (γ w) := by
    rw [hu, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
      mul_comm (pos u), mul_inv_cancel_right]
  exact ⟨γ, eq, ⟨A, fun w => (eq w).symm.trans (he w), ha⟩, hc⟩

section RightTransvections

private theorem aut_ext {α β : MulAut F} (ha : α a = β a) (hb : α b = β b) : α = β :=
  MulEquiv.ext fun x => DFunLike.congr_fun (pair_unique α.toMonoidHom β.toMonoidHom ha hb) x

private def rightMoves : Subgroup (MulAut F) :=
  Subgroup.closure ({alongB 1, alongA 1} : Set (MulAut F))

private theorem alongA_mem (k : ℤ) : alongA k ∈ rightMoves := by
  let ρ : Multiplicative ℤ →* MulAut F := MonoidHom.mk' (fun n => alongA n.toAdd) (by
    intro m n
    apply aut_ext
    · simp only [MulAut.mul_apply, alongA_a]
    · simp only [MulAut.mul_apply, alongA_b, map_mul, map_zpow, alongA_a, toAdd_mul,
        zpow_add, mul_assoc])
  have h : ρ (ofAdd 1) ∈ rightMoves := Subgroup.subset_closure (by simp [ρ])
  have hk := rightMoves.zpow_mem h k
  rw [← map_zpow, show (ofAdd (1 : ℤ)) ^ k = ofAdd k from toAdd.injective (by simp)] at hk
  exact hk

/- A quarter-turn of the abelianization, lifted by three right transvections. -/
private theorem quarter_mem : quarter ∈ rightMoves := by
  let R := alongB 1
  let L := alongA 1
  have hR : R ∈ rightMoves := Subgroup.subset_closure (by simp [R])
  have hLa : L⁻¹ a = a := by apply L.injective; simp [L, alongA_a]
  have hLb : L⁻¹ b = b * a⁻¹ := by apply L.injective; simp [L, alongA_b, alongA_a]
  have hq : quarter = R * L⁻¹ * R := by
    apply aut_ext <;>
      simp only [R, MulAut.mul_apply, map_mul, map_inv, hLa, hLb, alongB_a, alongB_b,
        zpow_one, quarter_a, quarter_b, c_eq] <;> group
  rw [hq]
  exact rightMoves.mul_mem (rightMoves.mul_mem hR (rightMoves.inv_mem (alongA_mem 1))) hR

/- Four quarter-turns lift to conjugation by the boundary word. -/
private theorem quarter_four : quarter ^ 4 = MulAut.conj meridian := by
  apply aut_ext <;> simp only [pow_succ', pow_zero, MulAut.one_apply, MulAut.mul_apply,
    MulAut.conj_apply, quarter_a, quarter_b, map_mul, map_inv, quarter_c] <;> group

private theorem pos_shear {w : F} {i j : ℤ} (hw : pos w = point i j) (k : ℤ) :
    pos (alongA k w) = point (i + j * k) j := by
  have h := abelian_read (pos.comp (alongA k).toMonoidHom) w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, alongA_a, alongA_b,
    map_mul, map_zpow, pos_a, pos_b, hw] at h
  rw [h]
  apply Prod.ext <;> apply toAdd.injective <;> simp [point]

/- Euclidean division on the abelianization: shear, then exchange the two coordinates up to sign. -/
private theorem horizontal {w : F} {i j : ℤ} (hw : pos w = point i j) :
    ∃ γ ∈ rightMoves, ∃ m : ℤ, pos (γ w) = point m 0 := by
  induction h : j.natAbs using Nat.strong_induction_on generalizing w i j with
  | _ n ih =>
    by_cases hj : j = 0
    · exact ⟨1, rightMoves.one_mem, i, by simpa [hj] using hw⟩
    let k := -(i / j)
    have he : i + j * k = i % j := by
      rw [show k = -(i / j) from rfl, mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact (Int.emod_add_mul_ediv i j).symm
    have hlt : (i % j).natAbs < n := by
      have := Int.emod_lt i hj
      have := Int.emod_nonneg i hj
      omega
    have hp := pos_quarter (pos_shear hw k)
    rw [he] at hp
    obtain ⟨γ, hγ, m, hm⟩ := ih _ hlt hp rfl
    exact ⟨γ * (quarter * alongA k), rightMoves.mul_mem hγ
      (rightMoves.mul_mem quarter_mem (alongA_mem k)), m, hm⟩

private theorem reduce_first (φ : MulAut F) :
    ∃ γ ∈ rightMoves, pos ((γ * φ) a) = pos a := by
  obtain ⟨γ, hγ, i, hi⟩ := horizontal (w := φ a) (i := (pos (φ a)).1.toAdd)
    (j := (pos (φ a)).2.toAdd) rfl
  let δ := γ * φ
  change pos (δ a) = point i 0 at hi
  have h := abelian_read (pos.comp δ⁻¹.toMonoidHom) (δ a)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply_self,
    hi, pos_a, point, toAdd_ofAdd, zpow_zero, mul_one] at h
  have he : (1 : ℤ) = ((pos (δ⁻¹ a)).1 ^ i).toAdd := congrArg (fun z : Deck => z.1.toAdd) h
  rw [toAdd_zpow, zsmul_eq_mul] at he
  have hd : i ∣ 1 := ⟨_, he⟩
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hd) with rfl | rfl
  · exact ⟨γ, hγ, hi⟩
  · refine ⟨quarter * (quarter * γ), rightMoves.mul_mem quarter_mem
      (rightMoves.mul_mem quarter_mem hγ), ?_⟩
    simpa [δ, pos_a] using pos_quarter (pos_quarter hi)

private theorem rightMoves_eq : MulAction.stabilizer (MulAut F) meridian = rightMoves := by
  have hle : rightMoves ≤ MulAction.stabilizer (MulAut F) meridian := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl | rfl)
    · exact alongB_c 1
    · exact alongA_c 1
  refine le_antisymm (fun φ hφ => ?_) hle
  obtain ⟨γ, hγ, he⟩ := reduce_first φ
  obtain ⟨m, k, h⟩ := vertical_stabilizer (γ * φ) ((MulAction.stabilizer _ meridian).mul_mem
    (hle hγ) hφ) he
  apply (rightMoves.mul_mem_cancel_left hγ).mp
  rw [h, map_zpow, ← quarter_four]
  exact rightMoves.mul_mem (rightMoves.zpow_mem (rightMoves.pow_mem quarter_mem 4) m) (alongA_mem k)

end RightTransvections

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures
open scoped commutatorElement

/-- **The stabilizer of the basic commutator in Aut(F₂) is generated by two right transvections.**
Let $a,b$ be the standard free generators of $F_2$. The subgroup of automorphisms fixing the
element $aba^{-1}b^{-1}$ is generated by the right transvections $R : (a,b) ↦ (ab,b)$ and
$L : (a,b) ↦ (a,ba)$.

See also C. Kassel and C. Reutenauer, A palindromization map for the free group,
Theoret. Comput. Sci. 409 (2008).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.stabilizer_commutator_eq_closure
    (R L : MulAut (FreeGroup (Fin 2)))
    (hRa : R (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1)
    (hRb : R (FreeGroup.of 1) = FreeGroup.of 1)
    (hLa : L (FreeGroup.of 0) = FreeGroup.of 0)
    (hLb : L (FreeGroup.of 1) = FreeGroup.of 1 * FreeGroup.of 0) :
    MulAction.stabilizer (MulAut (FreeGroup (Fin 2)))
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ =
      Subgroup.closure ({R, L} : Set (MulAut (FreeGroup (Fin 2)))) := by
  have hr : R = alongB 1 := aut_ext (hRa.trans (by rw [alongB_a, zpow_one]))
    (hRb.trans (alongB_b 1).symm)
  have hl : L = alongA 1 := aut_ext (hLa.trans (alongA_a 1).symm)
    (hLb.trans (by rw [alongA_b, zpow_one]))
  rw [hr, hl]
  exact rightMoves_eq
