/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Abelianization.Defs
public import MathlibExt.GroupTheory.FreeGroup.Automorphism.PuncturedPlane
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import MathlibExt.GroupTheory.FreeGroup.Hopfian

/-!
# A basis of the commutator subgroup of F₂ permuted up to conjugacy by the square of an automorphism

Let `β` be an automorphism of the free group of rank two whose action `A` on the abelianization `ℤ²`
has no nonzero periodic vector. We find loops around the squares of the grid, one for each square,
that form a basis of the kernel of the abelianization and that the square of `β` permutes, up to an
inner automorphism, through the square of an affine map `z ↦ v + A z`.

Write `β` as an inner twist of an automorphism `γ` that fixes or inverts the commutator of the
generators. For `γ` the rays give such a basis, with `v = 0`. The affine map of `β` has a fixed
point `-t / d` with rational coordinates, where `d` is positive. We read the words on a grid that is
coarser by the factor `d`. This fills all squares outside the class of `t` modulo `d`, and the
automorphism that `γ` induces on the readings has a basis of the required kind. It differs from `β`
by the conjugation by an element of the kernel.
-/

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open Multiplicative

/-- A basis of the kernel of the abelianization by conjugates of the commutator over the points of
`ℤ²`, on which the square of `β` acts, up to an inner automorphism, through the square of an affine
permutation of `ℤ²`. The linear part `A` of the action of `β` on `ℤ²` has no nonzero periodic
vectors, and `β` sends the commutator to a conjugate of the commutator or of its inverse by an
element over the translation part `offset`. -/
private structure Radial (β : MulAut F) where
  /-- The action of `β` on `ℤ²`. -/
  A : MulAut Deck
  equiv : ∀ w, pos (β w) = A (pos w)
  expanding : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1
  /-- The embedding of the free group on `ℤ²` onto the kernel of `pos`. -/
  j : K →* F
  inj : Function.Injective j
  plane : j.range = pos.ker
  basis : ∀ i, ∃ g, pos g = i ∧ j (FreeGroup.of i) = g * meridian * g⁻¹
  /-- The translation part of the affine permutation. -/
  offset : Deck
  /-- The affine permutation `z ↦ offset * A z` of `ℤ²`. -/
  perm : Equiv.Perm Deck
  affine : ∀ i, perm i = offset * A i
  peripheral : ∃ g, pos g = offset ∧
    (β meridian = g * meridian * g⁻¹ ∨ β meridian = g * meridian⁻¹ * g⁻¹)
  /-- The element by which the square of `β` conjugates the basis. -/
  x : K
  action : ∀ w, (β ^ 2) (j w) = j (x * FreeGroup.map (perm ^ 2 : Equiv.Perm Deck) w * x⁻¹)

/- A radial basis gives one for the twist by an element of the kernel of the abelianization. -/
private theorem kernel_inner {β : MulAut F} (R : Radial β) (u : F) (hu : pos u = 1) :
    Nonempty (Radial (MulAut.conj u * β)) := by
  have hm : u * β u ∈ R.j.range := by
    rw [R.plane, MonoidHom.mem_ker, map_mul, R.equiv, hu, map_one, one_mul]
  obtain ⟨r, hr⟩ := hm
  refine ⟨R.A, ?_, R.expanding, R.j, R.inj, R.plane, R.basis, R.offset,
    R.perm, R.affine, ?_, r * R.x, ?_⟩
  · intro w
    simp [MulAut.mul_apply, MulAut.conj_apply, hu, R.equiv]
  · obtain ⟨g, hg, hy⟩ := R.peripheral
    refine ⟨u * g, by rw [map_mul, hu, hg, one_mul], ?_⟩
    rcases hy with hy | hy
    · left; rw [MulAut.mul_apply, MulAut.conj_apply, hy]; group
    · right; rw [MulAut.mul_apply, MulAut.conj_apply, hy]; group
  · intro w
    have h (z : F) : ((MulAut.conj u * β) ^ 2) z = u * β u * (β ^ 2) z * (u * β u)⁻¹ := by
      simp only [pow_two, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]; group
    rw [h, R.action]
    simp only [map_mul, map_inv, hr]
    group

/- An injective endomorphism of `ℤ²` is invertible up to multiplication by a positive integer. -/
private theorem dilate (L : Deck →* Deck) (hi : Function.Injective L) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : Deck →* Deck, (∀ z, L (B z) = z ^ d) ∧ (∀ z, B (L z) = z ^ d) := by
  let a := (L (point 1 0)).1.toAdd
  let b := (L (point 0 1)).1.toAdd
  let c := (L (point 1 0)).2.toAdd
  let e := (L (point 0 1)).2.toAdd
  let Δ := a * e - b * c
  have h (i j : ℤ) : L (point i j) = point (a*i+b*j) (c*i+e*j) := deck_formula ..
  have hn : Δ ≠ 0 := by
    intro hz
    have h₁ : L (point e (-c)) = L 1 := by
      rw [h, map_one, show a * e + b * -c = 0 by linear_combination hz,
        show c * e + e * -c = 0 by ring]; rfl
    have h₂ : L (point (-b) a) = L 1 := by
      rw [h, map_one, show a * -b + b * a = 0 by ring,
        show c * -b + e * a = 0 by linear_combination hz]; rfl
    have h₃ := (point_inj (show point e (-c) = point 0 0 from hi h₁)).1
    have h₄ := (point_inj (show point (-b) a = point 0 0 from hi h₂)).1
    have he : L (point 0 1) = L 1 := by rw [h]; simp [h₃, neg_eq_zero.mp h₄, point]
    exact one_ne_zero (point_inj (show point 0 1 = point 0 0 from hi he)).2
  let s := Δ.sign
  have hs : s * Δ = Δ.natAbs := Int.sign_mul_self Δ
  let B : Deck →* Deck := MonoidHom.mk'
    (fun z : Deck => point (s * (e*z.1.toAdd - b*z.2.toAdd)) (s * (a*z.2.toAdd - c*z.1.toAdd)))
    (fun x y => by
      rw [pnt_mul]; simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]; congr 1 <;> ring)
  have hs' : s * (a*e-b*c) = (Δ.natAbs : ℤ) := hs
  have hB (z : Deck) : L (B z) = z ^ Δ.natAbs := by
    let i := z.1.toAdd
    let j := z.2.toAdd
    change L (point (s * (e*i-b*j)) (s * (a*j-c*i))) = point i j ^ Δ.natAbs
    rw [h, point_pow, ← hs']; congr 1 <;> ring
  exact ⟨Δ.natAbs, Int.natAbs_pos.mpr hn, B, hB, fun z => hi (by rw [hB, map_pow])⟩

/- The endomorphism `z ↦ A z / z` of `ℤ²`. -/
private def displacement (A : MulAut Deck) : Deck →* Deck := A.toMonoidHom / MonoidHom.id _

/- The values of the displacement. -/
private theorem displacement_apply (A : MulAut Deck) (z : Deck) : displacement A z = A z / z := rfl

/- If `A` fixes only the trivial point, the displacement is injective. -/
private theorem displacement_inj {A : MulAut Deck} (h : ∀ z, A z = z → z = 1) :
    Function.Injective (displacement A) := by
  exact (injective_iff_map_eq_one _).mpr fun z hz => h z (div_eq_one.mp hz)

private theorem edgeRead_repeat {G : Type} [Group G] {f : Fin 2 → Deck → G} (z r : Deck)
    (h : ∀ i y, f i (y * r) = f i y) (w : F) : edgeRead f w (z * r) = edgeRead f w z := by
  induction w using FreeGroup.induction_on generalizing z with
  | one => simp [edgeRead_one]
  | of i => simp only [edgeRead_of, h]
  | inv_of i ih => rw [edgeRead_inv, edgeRead_inv, mul_right_comm, ih]
  | mul u v hu hv => rw [edgeRead_mul, edgeRead_mul, hu, mul_right_comm, hv]

/- The remainder modulo `d`. -/
private def digit (d : ℕ) (x : ℤ) := (x % d).toNat
/- The number of multiples of `d` passed by a unit step. -/
private def cross (d : ℕ) (x : ℤ) := (x + 1) / d - x / d
/- The integral part of the quotient of a point by `d`. -/
private def floorDeck (d : ℕ) (z : Deck) := point (z.1.toAdd / d) (z.2.toAdd / d)

private theorem digit_lt {d : ℕ} (hd : 0 < d) (x : ℤ) : digit d x < d := by
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < d by omega)
  unfold digit; omega

private theorem digit_cast {d : ℕ} (hd : 0 < d) (x : ℤ) : (digit d x : ℤ) = x % d :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem cross_period {d : ℕ} (hd : 0 < d) (x y : ℤ) :
    cross d (x + d * y) = cross d x := by
  have h : (d : ℤ) ≠ 0 := by omega
  unfold cross
  rw [add_right_comm, Int.add_mul_ediv_left _ _ h, Int.add_mul_ediv_left _ _ h]; ring

private theorem next_digit {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (digit d x + 1 < d ∧ digit d (x+1) = digit d x + 1 ∧ cross d x = 0) ∨
    (digit d x + 1 = d ∧ digit d (x+1) = 0 ∧ cross d x = 1) := by
  have h := digit_lt hd x
  have h₁ := digit_lt hd (x+1)
  have h₂ : (digit d x : ℤ) + 1 = (digit d (x+1) : ℤ) + d * cross d x := by
    rw [digit_cast hd, digit_cast hd, cross]
    linear_combination Int.emod_add_mul_ediv x (d : ℤ) - Int.emod_add_mul_ediv (x+1) (d : ℤ)
  have h₃ : 0 ≤ cross d x := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show cross d x ≤ -1 by omega) (Int.natCast_nonneg d)
    omega
  have h₄ : cross d x ≤ 1 := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show 2 ≤ cross d x by omega) (Int.natCast_nonneg d)
    omega
  rcases (show cross d x = 0 ∨ cross d x = 1 by omega) with hx | hx <;>
    simp only [hx, mul_zero, mul_one] at h₂ <;> omega

private theorem floor_mul {d : ℕ} (hd : 0 < d) (z r : Deck) :
    floorDeck d (z * r ^ d) = floorDeck d z * r := by
  have hn : (d : ℤ) ≠ 0 := by omega
  change floorDeck d (point z.1.toAdd z.2.toAdd * point r.1.toAdd r.2.toAdd ^ d) =
    floorDeck d z * point r.1.toAdd r.2.toAdd
  rw [point_pow, pnt_mul]
  simp only [floorDeck, point, toAdd_ofAdd, Int.add_mul_ediv_left _ _ hn]
  rfl

/- The weights that record the passages of multiples of `d`. -/
private def signal (d : ℕ) (i : Fin 2) (z : Deck) : F :=
  if i = 0 then a ^ cross d z.1.toAdd else b ^ cross d z.2.toAdd

/- The word that the path of `w` reads in the coarse grid of side `d`. -/
private def block (d : ℕ) (w : F) (z : Deck) := edgeRead (signal d) w z

private theorem block_mul (d : ℕ) (u v : F) (z : Deck) :
    block d (u * v) z = block d u z * block d v (z * pos u) := edgeRead_mul _ _ _ _

private theorem block_a (d : ℕ) (z : Deck) : block d a z = a ^ cross d z.1.toAdd :=
  edgeRead_of _ _ _
private theorem block_b (d : ℕ) (z : Deck) : block d b z = b ^ cross d z.2.toAdd :=
  edgeRead_of _ _ _

private theorem block_one (d : ℕ) (z : Deck) : block d 1 z = 1 := edgeRead_one _ _
private theorem block_inv (d : ℕ) (w : F) (z : Deck) :
    block d w⁻¹ z = (block d w (z * (pos w)⁻¹))⁻¹ := edgeRead_inv _ _ _

private theorem block_repeat {d : ℕ} (hd : 0 < d) (w : F) (z r : Deck) :
    block d w (z * r ^ d) = block d w z := by
  apply edgeRead_repeat
  intro i x
  simp only [signal, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, toAdd_mul, toAdd_pow,
    nsmul_eq_mul, cross_period hd]

private theorem block_pos (d : ℕ) (w : F) (z : Deck) :
    pos (block d w z) = floorDeck d (z * pos w) / floorDeck d z := by
  induction w using FreeGroup.induction_on generalizing z with
  | one => simp [block_one]
  | of i =>
    fin_cases i
    · change pos (block d a z) = _
      rw [block_a, map_zpow, pos_a]
      change _ = floorDeck d (z * pos a) / _
      rw [pos_a]
      apply Prod.ext <;> apply toAdd.injective <;> simp [floorDeck, point, cross]
    · change pos (block d b z) = _
      rw [block_b, map_zpow, pos_b]
      change _ = floorDeck d (z * pos b) / _
      rw [pos_b]
      apply Prod.ext <;> apply toAdd.injective <;> simp [floorDeck, point, cross]
  | inv_of i ih => rw [block_inv, map_inv, ih, inv_mul_cancel_right, map_inv, inv_div]
  | mul u v hu hv =>
    rw [block_mul, map_mul, hu, hv, map_mul, ← mul_assoc z]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private theorem cross_iff {d : ℕ} (hd : 0 < d) (i : ℤ) : cross d i = 1 ↔ (d : ℤ) ∣ i+1 := by
  rw [Int.dvd_iff_emod_eq_zero, ← digit_cast hd]
  rcases next_digit hd i with h | h <;> omega

private theorem marked_iff (d : ℕ) (z : Deck) :
    (∃ r : Deck, z * point 1 1 = r ^ d) ↔
    (d : ℤ) ∣ z.1.toAdd + 1 ∧ (d : ℤ) ∣ z.2.toAdd + 1 := by
  change (∃ r : Deck, point z.1.toAdd z.2.toAdd * point 1 1 = r ^ d) ↔ _
  rw [pnt_mul]
  constructor
  · rintro ⟨r, hr⟩
    rw [show r ^ d = point r.1.toAdd r.2.toAdd ^ d from rfl, point_pow] at hr
    exact ⟨⟨_, (point_inj hr).1⟩, ⟨_, (point_inj hr).2⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨point x y, by rw [point_pow, hx, hy]⟩

open scoped Classical in
private theorem block_c {d : ℕ} (hd : 0 < d) (z : Deck) :
    block d meridian z = if ∃ r : Deck, z * point 1 1 = r ^ d then meridian else 1 := by
  have hm : meridian = a * b * (b * a)⁻¹ := by rw [mul_inv_rev]; rfl
  rw [hm, block_mul, block_inv, show pos (a * b) = pos (b * a) by
    rw [map_mul, map_mul, mul_comm], mul_inv_cancel_right, block_mul, block_mul, block_a, block_a,
    block_b, block_b, ← hm, marked_iff, ← cross_iff hd, ← cross_iff hd]
  have h₁ : (z * pos a).2 = z.2 := by simp [pos_a, point]
  have h₂ : (z * pos b).1 = z.1 := by simp [pos_b, point]
  rw [h₁, h₂]
  rcases next_digit hd z.1.toAdd with hx | hx <;> rcases next_digit hd z.2.toAdd with hy | hy <;>
    simp [hx.2.2, hy.2.2, hm]

private theorem block_pow_a (d i : ℕ) (z : Deck) :
    block d (a ^ i) z = a ^ ((z.1.toAdd + i) / d - z.1.toAdd / d) := by
  induction i with
  | zero => simp [block_one]
  | succ i ih =>
    rw [pow_succ, block_mul, ih, block_a, map_pow, pos_a, point_pow, Prod.fst_mul, toAdd_mul,
      ← zpow_add]
    simp [cross, ← add_assoc]

private theorem block_pow_b (d i : ℕ) (z : Deck) :
    block d (b ^ i) z = b ^ ((z.2.toAdd + i) / d - z.2.toAdd / d) := by
  induction i with
  | zero => simp [block_one]
  | succ i ih =>
    rw [pow_succ, block_mul, ih, block_b, map_pow, pos_b, point_pow, Prod.snd_mul, toAdd_mul,
      ← zpow_add]
    simp [cross, ← add_assoc]

/- The endomorphism that sends each generator to its `d`-th power. -/
private def stretch (d : ℕ) := pair (a ^ d) (b ^ d)

private theorem pos_stretch (d : ℕ) (w : F) : pos (stretch d w) = (pos w) ^ d := by
  have he : pos.comp (stretch d) = (powMonoidHom d).comp pos :=
    pair_unique _ _ (by simp [stretch, pair_a]) (by simp [stretch, pair_b])
  exact DFunLike.congr_fun he w

private theorem block_stretch {d : ℕ} (hd : 0 < d) (w : F) (z : Deck) :
    block d (stretch d w) z = w := by
  have h (i : ℤ) : (i + d) / d - i / d = 1 := by
    have hi := Int.add_mul_ediv_left i 1 (show (d : ℤ) ≠ 0 by omega)
    simpa using sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hi : (i + d)/d = 1 + i/d)
  induction w using FreeGroup.induction_on generalizing z with
  | one => rw [map_one, block_one]
  | of i =>
    fin_cases i
    · change block d (pair _ _ a) z = a; rw [pair_a, block_pow_a, h, zpow_one]
    · change block d (pair _ _ b) z = b; rw [pair_b, block_pow_b, h, zpow_one]
  | inv_of i ih => rw [map_inv, block_inv, ih]
  | mul u v hu hv => rw [map_mul, block_mul, hu, hv]

section BlockAutomorphism

variable {γ : MulAut F} {A : MulAut Deck} {d : ℕ} {t v : Deck}

/- The starting point for the class of `t`. -/
private def start (t : Deck) := (t * point 1 1)⁻¹

private theorem mark_iff (z t : Deck) (d : ℕ) :
    (∃ r, z * point 1 1 = r ^ d) ↔ ∃ r, z / start t = t * r ^ d := by
  have h : z / start t = t * (z * point 1 1) := by
    rw [start, div_eq_mul_inv, inv_inv, mul_left_comm]
  rw [h]
  simp

private theorem mark_back (ht : A t = t * v ^ d) {z : Deck}
    (h : ∃ r, A z = t * r ^ d) : ∃ r, z = t * r ^ d := by
  obtain ⟨r, hr⟩ := h
  refine ⟨A⁻¹ (v⁻¹ * r), A.injective ?_⟩
  rw [map_mul, map_pow, MulAut.apply_inv_self, ht, mul_pow, inv_pow, mul_assoc,
    mul_inv_cancel_left, hr]

/- The point of `w` is a multiple of `d`. -/
private def big (d : ℕ) (w : F) := ∃ r, pos w = r ^ d

private theorem big_inv (h : ∀ w, pos (γ w) = A (pos w)) {w : F}
    (hw : big d w) : big d (γ⁻¹ w) := by
  obtain ⟨r, hr⟩ := hw
  exact ⟨A⁻¹ r, A.injective (by rw [← h, MulAut.apply_inv_self, hr, map_pow,
    MulAut.apply_inv_self])⟩

private theorem deck_step {w : F} (hd : 0 < d) (z : Deck) (hw : big d w) :
    pos (block d w z) ^ d = pos w := by
  obtain ⟨r, hr⟩ := hw
  rw [block_pos, hr, floor_mul hd, mul_comm (floorDeck d z), mul_div_cancel_right]

end BlockAutomorphism

section Filling

variable {γ : MulAut F} {A : MulAut Deck} {d : ℕ} {t v : Deck}

/- The points of the class of `t` modulo `d`. -/
private def chosen (d : ℕ) (t : Deck) (z : Deck) := t * z ^ d

/- The word read by the standard element over `t`. -/
private def focal (d : ℕ) (t : Deck) := block d (strand t) (start t)

/- The word read by `w` after all punctures outside the class of `t` modulo `d` are filled. -/
private def fill (d : ℕ) (t : Deck) (w : F) := (focal d t)⁻¹ * block d w (start t) * focal d t

private theorem block_loop (d : ℕ) (t : Deck) (w : F) :
    block d (loopAt w) (start t) = block d w (start t) *
      block d meridian (start t * pos w) * (block d w (start t))⁻¹ := by
  rw [loopAt, block_mul, block_mul, map_mul, pos_c, mul_one, block_inv, mul_inv_cancel_right]

/- A loop at a puncture of the class becomes a loop. -/
private theorem fill_loop {w : F} {z : Deck} (hd : 0 < d) (hw : pos w = chosen d t z) :
    fill d t (loopAt w) = loopAt ((focal d t)⁻¹ * block d w (start t)) := by
  have hh : ∃ r, start t * pos w * point 1 1 = r ^ d := by
    rw [mark_iff _ t, mul_div_cancel_left]
    exact ⟨z, hw⟩
  rw [fill, block_loop, block_c hd, ite_eq_left hh, loopAt]; group

/- A loop at a puncture outside the class becomes trivial. -/
private theorem fill_skip {w : F} (hd : 0 < d) (hw : ¬∃ z, pos w = chosen d t z) :
    fill d t (loopAt w) = 1 := by
  have hh : ¬∃ r, start t * pos w * point 1 1 = r ^ d := by
    rw [mark_iff _ t, mul_div_cancel_left]; exact hw
  rw [fill, block_loop, block_c hd, ite_eq_right hh]; group

private theorem focus_pos {w : F} {z : Deck} (hd : 0 < d) (hw : pos w = chosen d t z) :
    pos ((focal d t)⁻¹ * block d w (start t)) = z := by
  rw [map_mul, map_inv, focal, block_pos, block_pos, pos_strand, hw, chosen,
    ← mul_assoc (start t), floor_mul hd]
  rw [mul_comm (floorDeck d (start t * t)) z, mul_div_assoc, ← mul_assoc,
    mul_comm _ z, mul_assoc, inv_mul_cancel, mul_one]

/- Filling is multiplicative if the first factor lies over a multiple of `d`. -/
private theorem fill_mul (hd : 0 < d) (t : Deck) {w : F} (hw : big d w) (u : F) :
    fill d t (w * u) = fill d t w * fill d t u := by
  obtain ⟨r, hr⟩ := hw
  rw [fill, fill, fill, block_mul, hr, block_repeat hd]; group

private theorem fill_one (d : ℕ) (t : Deck) : fill d t 1 = 1 := by simp [fill, block_one]

/- Filling divides the points that are multiples of `d` by `d`. -/
private theorem fill_pos (hd : 0 < d) (t : Deck) {w : F} (hw : big d w) :
    pos (fill d t w) ^ d = pos w := by
  rw [fill, map_mul, map_mul, map_inv, mul_comm ((pos (focal d t))⁻¹),
    mul_assoc, inv_mul_cancel, mul_one, deck_step hd _ hw]

private theorem fill_surj (hd : 0 < d) (t : Deck) (w : F) :
    ∃ l, pos l = pos w ^ d ∧ fill d t l = w := by
  refine ⟨stretch d (focal d t * w * (focal d t)⁻¹), ?_, ?_⟩
  · rw [pos_stretch, map_mul, map_mul, map_inv, mul_comm (pos (focal d t)), mul_inv_cancel_right]
  · rw [fill, block_stretch hd]; group

private theorem fill_target (hd : 0 < d) (t : Deck) : fill d t (loopAt (strand t)) = meridian := by
  have ht : pos (strand t) = chosen d t 1 := by simp [chosen, pos_strand]
  rw [fill_loop hd ht, focal, inv_mul_cancel, loopAt]; group

end Filling

section Kept

variable {γ : MulAut F} {A : MulAut Deck} {d : ℕ} {t v : Deck}

private theorem LinearBasis.pos_one (B : LinearBasis γ A) (w : K) : pos (B.j w) = 1 := by
  rw [← MonoidHom.mem_ker, ← B.plane]; exact ⟨w, rfl⟩

/- The kernel of the abelianization lies over a multiple of `d`. -/
private theorem big_one {w : F} (h : pos w = 1) (d : ℕ) : big d w := ⟨1, by rw [one_pow, h]⟩

/- The filling on the kernel of the abelianization, in terms of a basis. -/
private def collapsed (hd : 0 < d) (t : Deck) (B : LinearBasis γ A) : K →* F :=
  MonoidHom.mk' (fun w => fill d t (B.j w)) fun w z => by
    rw [map_mul, fill_mul hd t (big_one (B.pos_one w) d)]

/- The filling on the letters in the class of `t` modulo `d`. -/
private def kept (hd : 0 < d) (t : Deck) (B : LinearBasis γ A) :=
  (collapsed hd t B).comp (FreeGroup.map (chosen d t))

private theorem kept_letters (hd : 0 < d) (t : Deck) (B : LinearBasis γ A) (i : Deck) :
    ∃ g, pos g = i ∧ kept hd t B (FreeGroup.of i) = g * meridian * g⁻¹ := by
  obtain ⟨g, hg, he⟩ := B.basis (chosen d t i)
  refine ⟨_, focus_pos hd hg, ?_⟩
  change fill d t (B.j (FreeGroup.of (chosen d t i))) = _
  rw [he, fill_loop hd hg]; rfl

/- On the free basis, delete every letter outside the chosen class. This changes neither the
filling nor any other homomorphism `f` that kills those same letters. -/
private theorem discarded (hd : 0 < d) (t : Deck) (B : LinearBasis γ A) (f : K →* F)
    (hf : ∀ i, (¬∃ z, i = chosen d t z) → f (FreeGroup.of i) = 1) (w : K) :
    ∃ v, collapsed hd t B w = kept hd t B v ∧ f w = f (FreeGroup.map (chosen d t) v) := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1, by simp⟩
  | of i =>
    by_cases hi : ∃ z, i = chosen d t z
    · obtain ⟨z, rfl⟩ := hi
      exact ⟨FreeGroup.of z, rfl, rfl⟩
    · obtain ⟨u, hu, he⟩ := B.basis i
      refine ⟨1, ?_, by simp [hf i hi]⟩
      change fill d t (B.j (FreeGroup.of i)) = _
      rw [he, fill_skip hd (by rwa [hu] : ¬∃ z, pos u = chosen d t z), map_one]
  | inv_of i ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    exact ⟨v⁻¹, by rw [map_inv, hv, map_inv], by rw [map_inv, hv', map_inv, map_inv]⟩
  | mul u w hu hw =>
    obtain ⟨v, hv, hv'⟩ := hu
    obtain ⟨z, hz, hz'⟩ := hw
    exact ⟨v * z, by rw [map_mul, hv, hz, map_mul], by rw [map_mul, hv', hz', map_mul, map_mul]⟩

private theorem kept_basis (hd : 0 < d) (t : Deck) (B : LinearBasis γ A) :
    Function.Injective (kept hd t B) ∧ (kept hd t B).range = pos.ker := by
  refine basis_of_generates (kept_letters hd t B) fun w hw => ?_
  obtain ⟨l, hl, hl'⟩ := fill_surj hd t w
  rw [MonoidHom.mem_ker.mp hw, one_pow] at hl
  have hm : l ∈ B.j.range := by rw [B.plane, MonoidHom.mem_ker, hl]
  obtain ⟨u, rfl⟩ := hm
  rw [← hl']
  obtain ⟨v, hv, _⟩ := discarded hd t B 1 (by simp) u
  exact ⟨v, hv.symm⟩

/- The affine map `z ↦ v * A z`. -/
private def orbitMap (A : MulAut Deck) (v : Deck) := A.toEquiv.trans (Equiv.mulLeft v)

private theorem chosen_action (ht : A t = t * v ^ d) (i : Deck) :
    A (chosen d t i) = chosen d t (orbitMap A v i) := by
  change A (t * i ^ d) = t * (v * A i) ^ d
  rw [map_mul, ht, map_pow, mul_pow, mul_assoc]

private theorem kept_moves {φ : MulAut F} (hd : 0 < d) (ht : A t = t * v ^ d)
    (h : ∀ w, pos (γ w) = A (pos w))
    (hf : ∀ w, big d w → φ (fill d t w) = fill d t (γ w))
    (B : LinearBasis (γ ^ 2) (A ^ 2)) (w : K) :
    (φ ^ 2) (kept hd t B w) =
      kept hd t B (FreeGroup.map (orbitMap A v ^ 2 : Equiv.Perm Deck) w) := by
  have hr (w : K) : (φ ^ 2) (collapsed hd t B w) =
      collapsed hd t B (FreeGroup.map (A ^ 2 : MulAut Deck) w) := by
    change (φ ^ 2) (fill d t (B.j w)) = fill d t (B.j _)
    have he : pos (γ (B.j w)) = 1 := by rw [h, B.pos_one, map_one]
    rw [pow_two, MulAut.mul_apply, hf _ (big_one (B.pos_one _) d), hf _ (big_one he d),
      ← B.equiv, show ∀ z, (γ ^ 2) z = γ (γ z) by intro z; rw [pow_two, MulAut.mul_apply]]
  rw [kept, MonoidHom.comp_apply, hr, MonoidHom.comp_apply, FreeGroup.map.comp, FreeGroup.map.comp]
  have hh : ⇑(A ^ 2 : MulAut Deck) ∘ chosen d t =
      chosen d t ∘ ⇑(orbitMap A v ^ 2 : Equiv.Perm Deck) := by
    funext i
    simp only [Function.comp_apply, pow_two, MulAut.mul_apply, Equiv.Perm.mul_apply,
      chosen_action ht]
  rw [hh]

end Kept

section Radial

variable {γ φ : MulAut F} {A : MulAut Deck} {d : ℕ} {t v : Deck}

/- Filling is compatible with inverses over multiples of `d`. -/
private theorem fill_inv (hd : 0 < d) (t : Deck) {w : F} (hw : big d w) :
    fill d t w⁻¹ = (fill d t w)⁻¹ := by
  have e := fill_mul hd t hw w⁻¹
  rw [mul_inv_cancel, fill_one] at e
  exact (inv_eq_of_mul_eq_one_right e.symm).symm

/- If the filling kills a word `w` over a multiple of `d`, it also kills `γ w`. Such a `w`
lies over the origin. In the basis of the kernel of `pos`, the filling kills the letters
outside the chosen class even after applying `γ`. The remaining letters map to a free basis,
so deleting the other letters reduces `w` to the identity. -/
private theorem fill_kernel (hd : 0 < d) (ht : A t = t * v ^ d)
    (h : ∀ w, pos (γ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (B : LinearBasis (γ ^ 2) (A ^ 2)) {w : F} (hw : big d w) (hz : fill d t w = 1) :
    fill d t (γ w) = 1 := by
  have hp := fill_pos hd t hw
  rw [hz, map_one, one_pow] at hp
  obtain ⟨u, rfl⟩ : w ∈ B.j.range := by rw [B.plane, MonoidHom.mem_ker, ← hp]
  let f : K →* F := MonoidHom.mk' (fun x => fill d t (γ (B.j x))) fun x y => by
    rw [map_mul, map_mul, fill_mul hd t (big_one (by rw [h, B.pos_one, map_one]) d)]
  have hf (i) (hi : ¬∃ z, i = chosen d t z) : f (FreeGroup.of i) = 1 := by
    obtain ⟨g, hg, he⟩ := B.basis i
    have hs := fill_skip (w := γ g) (t := t) hd (by
      rw [h, hg]; exact fun h' => hi (mark_back ht h'))
    change fill d t (γ (B.j (FreeGroup.of i))) = _
    rw [he, loopAt, map_mul, map_mul, map_inv]
    rcases hc with hc | hc
    · rw [hc]; exact hs
    · rw [hc, show γ g * meridian⁻¹ * (γ g)⁻¹ = (loopAt (γ g))⁻¹ by unfold loopAt; group,
        fill_inv hd t (big_one (by simp [loopAt, pos_c]) d), hs, inv_one]
  obtain ⟨z, he, hf'⟩ := discarded hd t B f hf u
  have hz' : z = 1 := (kept_basis hd t B).1 (he.symm.trans (hz.trans (map_one _).symm))
  change f u = 1
  rw [hf', hz', map_one, map_one]

/- For `d > 0`, suppose `γ` fixes or inverts the commutator, acts on `ℤ²` by `A` with
`A t = t * v ^ d`, and has a linear basis for its square. Then `γ` induces an automorphism
after the filling. -/
private theorem fill_equivariant (hd : 0 < d) (ht : A t = t * v ^ d)
    (h : ∀ w, pos (γ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (B : LinearBasis (γ ^ 2) (A ^ 2)) :
    ∃ φ : MulAut F, (∀ w, pos (φ w) = A (pos w)) ∧
      ∀ w, big d w → φ (fill d t w) = fill d t (γ w) := by
  choose s hs hs' using fill_surj hd t
  have hb (x) : big d (s x) := ⟨_, hs x⟩
  have hg {w} (hw : big d w) : big d (γ w) := by
    obtain ⟨a, ha⟩ := hw
    exact ⟨A a, by rw [h, ha, map_pow]⟩
  let f (x : F) := fill d t (γ (s x))
  have he (w) (hw : big d w) : f (fill d t w) = fill d t (γ w) := by
    let z := s (fill d t w)
    have hz : big d z := hb _
    have hzw : big d (z * w⁻¹) := big_one (by
      rw [map_mul, map_inv, show pos z = _ from hs _, fill_pos hd t hw, mul_inv_cancel]) d
    have he := fill_kernel hd ht h hc B hzw (by
      rw [fill_mul hd t hz, fill_inv hd t hw, show fill d t z = _ from hs' _, mul_inv_cancel])
    rw [map_mul, map_inv, fill_mul hd t (hg hz), fill_inv hd t (hg hw), mul_inv_eq_one] at he
    exact he
  let e : F →* F := MonoidHom.mk' f fun x y => by
    have H := he (s x * s y) ⟨pos x * pos y, by rw [map_mul, hs, hs, mul_pow]⟩
    rwa [fill_mul hd t (hb x), hs', hs', map_mul, fill_mul hd t (hg (hb x))] at H
  have surj : Function.Surjective e := fun x =>
    ⟨_, (he _ (big_inv h (hb x))).trans (by rw [MulAut.apply_inv_self, hs'])⟩
  refine ⟨MulEquiv.ofBijective e
    ⟨(IsFreeGroup.injective_of_surjective_of_fg_and_shift_not_injective.1 F e surj).1, surj⟩,
    fun x => ?_, he⟩
  change pos (fill d t (γ (s x))) = _
  apply (pow_left_inj hd.ne').mp
  rw [fill_pos hd t (hg (hb x)), h, hs, map_pow]

/- The induced automorphism sends the commutator to a conjugate, by an element over `v`, of its
image under the given automorphism. -/
private theorem fill_c (hd : 0 < d) (ht : A t = t * v ^ d)
    (h : ∀ w, pos (γ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (hf : ∀ w, big d w → φ (fill d t w) = fill d t (γ w)) :
    ∃ r, pos r = v ∧ φ meridian = r * γ meridian * r⁻¹ := by
  let u := strand t
  let w := γ u * u⁻¹
  have hu : pos u = t := pos_strand _
  have hw : pos w = v ^ d := by
    rw [show w = _ from rfl, map_mul, map_inv, h, hu, ht, mul_comm t, mul_inv_cancel_right]
  have hm : big d w := ⟨v, hw⟩
  have hl : pos (loopAt u) = 1 := by
    rw [loopAt, map_mul, map_mul, map_inv, pos_c, mul_one, mul_inv_cancel]
  have hz : fill d t (loopAt u) = meridian := fill_target hd t
  have hφ := hf _ (big_one hl d)
  rw [hz] at hφ
  refine ⟨fill d t w, pow_left_injective hd.ne' ((fill_pos hd _ hm).trans hw), ?_⟩
  rw [hφ]
  rcases hc with hc | hc
  · have e : γ (loopAt u) = w * (loopAt u * w⁻¹) := by
      unfold loopAt w
      rw [map_mul, map_mul, map_inv, hc]; group
    rw [hc, e, fill_mul hd _ hm, fill_mul hd _ (big_one hl d), hz, fill_inv hd _ hm, mul_assoc]
  · have e : γ (loopAt u) = w * ((loopAt u)⁻¹ * w⁻¹) := by
      unfold loopAt w
      rw [map_mul, map_mul, map_inv, hc]; group
    have hli : pos (loopAt u)⁻¹ = 1 := by rw [map_inv, hl, inv_one]
    rw [hc, e, fill_mul hd _ hm, fill_mul hd _ (big_one hli d), fill_inv hd _ (big_one hl d),
      hz, fill_inv hd _ hm, mul_assoc]

private theorem residual_conjugator (h : ∀ w, pos (γ w) = A (pos w))
    (hφ : ∀ w, pos (φ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (u r : F) (hr : pos r = pos u) (he : φ meridian = r * γ meridian * r⁻¹) :
    ∃ s, pos s = 1 ∧ MulAut.conj u * γ = MulAut.conj s * φ := by
  obtain ⟨g, hg⟩ := nielsen φ γ fun w => (hφ w).trans (h w).symm
  rw [hg, MulAut.mul_apply, MulAut.conj_apply] at he
  have e : r⁻¹ * g * γ meridian * (r⁻¹ * g)⁻¹ = γ meridian := by
    rw [mul_inv_rev, inv_inv, mul_assoc r⁻¹, mul_assoc r⁻¹,
      ← mul_assoc (g * γ meridian), he]; group
  have hcm : Commute (r⁻¹ * g) meridian := by
    have c : Commute (r⁻¹ * g) (γ meridian) := mul_inv_eq_iff_eq_mul.mp e
    rcases hc with h | h
    · rwa [h] at c
    · rw [h] at c; simpa using c.inv_right
  obtain ⟨k, hk⟩ := commute_meridian hcm
  change meridian ^ k = r⁻¹ * g at hk
  have hpos := congrArg pos hk
  rw [map_zpow, pos_c, one_zpow, map_mul, map_inv, hr, eq_comm, inv_mul_eq_one] at hpos
  refine ⟨u * g⁻¹, by rw [map_mul, map_inv, hpos, mul_inv_cancel], ?_⟩
  rw [hg, map_mul, map_inv]; group

private theorem dilated_basis {γ : MulAut F} {A : MulAut Deck}
    (h : ∀ w, pos (γ w) = A (pos w))
    (hc : γ meridian = meridian ∨ γ meridian = meridian⁻¹)
    (ha : ∀ m : ℕ, 0 < m → ∀ z, (A ^ m) z = z → z = 1) (u : F) :
    Nonempty (Radial (MulAut.conj u * γ)) := by
  obtain ⟨d, hd, B, hB, _⟩ := dilate (displacement A)
    (displacement_inj (by simpa using ha 1 Nat.one_pos))
  let t := B (pos u)
  have ht : A t = t * pos u ^ d := by
    have hh := hB (pos u)
    rw [displacement_apply, div_eq_iff_eq_mul, mul_comm] at hh
    exact hh
  obtain ⟨J⟩ := square_linear h hc ha
  obtain ⟨φ, hφ, hf⟩ := fill_equivariant hd ht h hc J
  obtain ⟨r, hr, he⟩ := fill_c hd ht h hc hf
  obtain ⟨s, hs, hs'⟩ := residual_conjugator h hφ hc u r hr he
  have hj := kept_basis hd t J
  have R : Radial φ := {
    A := A, equiv := hφ, expanding := ha, j := kept hd t J, inj := hj.1,
    plane := hj.2, basis := kept_letters hd t J, offset := pos u,
    perm := orbitMap A (pos u), affine := fun _ => rfl,
    peripheral := ⟨r, hr, by rcases hc with h | h <;> simp [he, h]⟩,
    x := 1, action := fun w => by rw [one_mul, inv_one, mul_one]; exact kept_moves hd ht h hf J w }
  rw [hs']
  exact kernel_inner R s hs

-- An automorphism without nonzero periodic vectors in the abelianization has a radial basis.
private theorem radial_basis (β : MulAut F) (h : ExpandingPlane β) : Nonempty (Radial β) := by
  obtain ⟨γ, he, ⟨A, hg, ha⟩, hc⟩ := normalized h
  obtain ⟨v, hv⟩ := nielsen _ _ he
  rw [hv]
  exact dilated_basis hg hc ha v

end Radial

/- The abelianization of the free group of rank two is `ℤ²` through `pos`, and the kernel of `pos`
is the commutator subgroup. -/
private theorem abelianization_deck : ∃ e : Group.Abelianization F ≃* Deck,
    (∀ w, e (Group.Abelianization.of w) = pos w) ∧ pos.ker = commutator F := by
  have ho (w : F) (h : pos w = 1) : Group.Abelianization.of w = 1 := by
    rw [abelian_read Group.Abelianization.of w, h]; simp
  exact ⟨MulEquiv.ofBijective (Group.Abelianization.lift pos)
    ⟨(injective_iff_map_eq_one _).mpr fun v hv => by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective v
      exact ho w hv, fun z => ⟨Group.Abelianization.of (strand z), pos_strand z⟩⟩,
    fun w => rfl, le_antisymm (fun w hw => by rw [← Group.Abelianization.ker_of]; exact ho w hw)
      (Group.Abelianization.commutator_le_ker pos)⟩

/- An automorphism whose positive powers fix modulo the commutator subgroup no element outside it
acts on `ℤ²` without nonzero periodic vectors. -/
private theorem expanding_of_commutator {β : MulAut F}
    (hβ : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (β ^ m) w ∈ commutator F → w ∈ commutator F) :
    ExpandingPlane β := by
  obtain ⟨e, he, hk⟩ := abelianization_deck
  let A : MulAut Deck := (e.symm.trans β.abelianizationCongr).trans e
  have hA (w : F) : pos (β w) = A (pos w) := by
    change _ = e (β.abelianizationCongr (e.symm (pos w)))
    rw [← he w, e.symm_apply_apply, ← he (β w)]
    rfl
  refine ⟨A, hA, fun m hm z hz => ?_⟩
  have hp := pos_zpow hA m (strand z)
  rw [zpow_natCast, zpow_natCast, pos_strand, hz] at hp
  have h := hβ m hm (strand z) (by
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, hp, pos_strand, inv_mul_cancel])
  rwa [← hk, MonoidHom.mem_ker, pos_strand] at h

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures in
/-- **A basis of the commutator subgroup of $F_2$ permuted up to conjugacy by the square of an
automorphism without nontrivial periodic vectors.** Let $F$ be the free group with basis $a, b$, let
$V$ be its abelianization, written multiplicatively, and let $c = a b a^{-1} b^{-1}$. Let $\beta$ be
an automorphism of $F$, and let $A$ be the automorphism of $V$ that it induces. Suppose that no
positive power of $A$ fixes a nontrivial element of $V$.

Then there are an element $t$ of $V$, an element $x$ of the commutator subgroup $[F, F]$ and
conjugates $c_v = g_v c g_v^{-1}$ for $v \in V$, where $g_v$ maps to $v$ in $V$, such that the
elements $c_v$ form a free basis of $[F, F]$ and
$\beta^2(c_v) = x \, c_{\sigma(\sigma(v))} \, x^{-1}$ for all $v$, where $\sigma(v) = t A(v)$.
Moreover, $\beta(c)$ is the conjugate of $c$ or of $c^{-1}$ by an element that maps to $t$. In the
formal statement, $j$ is the homomorphism from the free group on the set $V$ to $F$ that sends $v$
to $c_v$, and $x$ is given by its preimage under $j$. -/
public theorem FreeGroup.exists_basis_commutator_permuted_by_sq (β : MulAut (FreeGroup (Fin 2)))
    (hβ : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (β ^ m) w ∈ commutator (FreeGroup (Fin 2)) →
      w ∈ commutator (FreeGroup (Fin 2))) :
    let V := Group.Abelianization (FreeGroup (Fin 2))
    let c : FreeGroup (Fin 2) := of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹
    ∃ (j : FreeGroup V →* FreeGroup (Fin 2)) (t : V) (x : FreeGroup V),
      Function.Injective j ∧ j.range = commutator (FreeGroup (Fin 2)) ∧
      (∀ v, ∃ g, Group.Abelianization.of g = v ∧ j (of v) = g * c * g⁻¹) ∧
      (∃ g, Group.Abelianization.of g = t ∧ (β c = g * c * g⁻¹ ∨ β c = g * c⁻¹ * g⁻¹)) ∧
      let σ (v : V) := t * Group.Abelianization.map β.toMonoidHom v
      ∀ w, β (β (j w)) = j (x * map (σ ∘ σ) w * x⁻¹) := by
  intro V c
  obtain ⟨e, he, hk⟩ := abelianization_deck
  obtain ⟨R⟩ := radial_basis β (expanding_of_commutator hβ)
  refine ⟨R.j.comp (map e), e.symm R.offset, map e.symm R.x,
    R.inj.comp (map_injective e.injective), ?_, fun v => ?_, ?_, fun w => ?_⟩
  · rw [← hk, ← R.plane, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
      (map_surjective e.surjective), ← MonoidHom.range_eq_map]
  · obtain ⟨g, hg, hj⟩ := R.basis (e v)
    exact ⟨g, e.injective ((he g).trans hg), hj⟩
  · obtain ⟨g, hg, hc⟩ := R.peripheral
    exact ⟨g, e.injective (by rw [he, hg, e.apply_symm_apply]), hc⟩
  · have hσ (v : V) : e (e.symm R.offset * Group.Abelianization.map β.toMonoidHom v) =
        R.perm (e v) := by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective v
      rw [R.affine]
      exact (e.map_mul _ _).trans (congrArg₂ _ (e.apply_symm_apply _)
        ((he (β w)).trans ((R.equiv w).trans (congrArg R.A (he w).symm))))
    have hx : map e (map e.symm R.x) = R.x := by
      rw [map.comp, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, map.id]
    have h := R.action (map e w)
    rw [pow_two, MulAut.mul_apply] at h
    refine h.trans (congrArg R.j ?_)
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hx, map.comp, map.comp]
    congr 4
    funext v
    simp only [Function.comp_apply, hσ, pow_two, Equiv.Perm.mul_apply]
