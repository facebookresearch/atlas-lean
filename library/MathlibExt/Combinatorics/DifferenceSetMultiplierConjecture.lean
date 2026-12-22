/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# The multiplier conjecture for abelian difference sets is false

A subset `D` of a finite abelian group `G` of order `v` is a *`(v, k, λ)` difference set* if
`|D| = k` and every nonzero `g : G` is a difference `d - d'` of elements of `D` in exactly `λ` ways.
The number `n = k - λ` is its *order*. An integer `s` coprime to `v` is a *multiplier* of `D` if
`s • D = D + g` for some `g : G`.

Hall and Ryser (*Cyclic incidence matrices*, Canad. J. Math. 3 (1951), 495–502) proved, for cyclic
difference sets (the abelian form came later), that a prime
`ℓ` with `ℓ ∣ n`, `ℓ ∤ v` and `ℓ > λ` is a multiplier, and asked whether the size condition
`ℓ > λ` is needed. The **multiplier conjecture** for abelian difference sets says that it is not:
every prime `ℓ` with `ℓ ∣ n` and `ℓ ∤ v` is a multiplier (see Gordon and Schmidt, Conjecture 1.2).

Lukas Kölsch, "A new family of abelian difference sets disproving the multiplier conjecture"
(arXiv:2612.07668v1, 4 December 2026, an unrefereed preprint; superseded by arXiv:2612.09665 v2,
revised 11 December 2026, by Feng, Kang, Kölsch, Schmidt and Xiang, which gives the smallest member
explicitly in its §2), builds, for `p` an odd prime,
`r ≥ 2`, `t = (p^r - 1)/(p - 1) = ℓ^b` a prime power and `m ≥ 2` with `p ∤ m`, a difference set in
`𝔽_p^r × ℤ/((t + 1) M)`, where `M = 1 + Q + … + Q^(m-1)` and `Q = t²`, whose order is divisible by the prime `ℓ`, with `ℓ` not dividing the group
order and `ℓ` not a multiplier. The smallest member is `p = 3`, `r = 2`, `t = 4`, `ℓ = 2`, `m = 2`:
a `(765, 192, 48)` difference set in `(ℤ/3)² × ℤ/85 ≅ ℤ/3 × ℤ/255`, which the preprint reports as
an open existence case of the Gordon–Schmidt survey and of the La Jolla Difference Sets Repository.

This file states the conjecture (`MultiplierConjecture`) and proves it false
(`multiplierConjecture_refuted`) with that member. The set is the one of the preprint,
`D = ⋃_{i ∈ R, 1 ≤ j ≤ 4} {(u, i + 17 j) : f_j u = i}`, where `R` is the set of exponents `i` with
`Tr_{𝔽₂₅₆/𝔽₁₆}(γ ^ i) = 1`, `γ` a generator of `𝔽₂₅₆ˣ`, and `f_1, …, f_4` are linear forms with the
four different kernels of `𝔽₃²`. The field `𝔽₂₅₆ = 𝔽₂[x]/(x⁸ + x⁴ + x³ + x² + 1)` is computed on bit
masks, with `γ = x`. No fact about finite fields is used: the three finite checks below are done by
the kernel (`decide +kernel`), which adds no axiom.

## Main declarations

- `IsDifferenceSet`, `IsMultiplier`, `MultiplierConjecture`: the definitions and the statement.
- `Koelsch.D`: the difference set. `Koelsch.isDifferenceSet`: it is a `(765, 192, 48)` difference
  set. `Koelsch.not_isMultiplier_two`: the prime `2` divides its order `144`, does not divide `765`,
  and is not a multiplier.
- `multiplierConjecture_refuted`: `¬ MultiplierConjecture`.

## Implementation notes

The kernel checks every count over the `765` elements of the group, using a bit mask `Koelsch.mask`
as a table of membership in `D` (bit `a + 3 b + 9 y` of `mask` is set exactly when
`((a, b), y) ∈ D`). `Koelsch.inD_iff_inMask` proves that this table is the set `D` defined from the
construction, so `mask` is not trusted: it was produced by a program and is checked entirely.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

section Statement

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of pairs `(a, b)` of elements of `D` with `a - b = g`. -/
def diffCount (D : Finset G) (g : G) : ℕ :=
  ((D ×ˢ D).filter fun p => p.1 - p.2 = g).card

/-- **Difference set.** `D` is a `(v, k, λ)` difference set in the finite abelian group `G`: the
group has `v` elements, `D` has `k` elements, and every nonzero `g : G` is a difference of two
elements of `D` in exactly `λ` ways. -/
def IsDifferenceSet [Fintype G] (D : Finset G) (v k lam : ℕ) : Prop :=
  Fintype.card G = v ∧ D.card = k ∧ ∀ g : G, g ≠ 0 → diffCount D g = lam

/-- **Multiplier of a difference set.** The integer `s` is a (numerical) multiplier of `D` when `s`
is coprime to the order of the group and `s • D` is a translate of `D`. -/
def IsMultiplier [Fintype G] (s : ℕ) (D : Finset G) : Prop :=
  Nat.Coprime s (Fintype.card G) ∧
    ∃ g : G, D.image (fun d => s • d) = D.image (fun d => d + g)

end Statement

/-- **The multiplier conjecture for abelian difference sets** (M. Hall, Jr. and H. J. Ryser, Cyclic
incidence matrices, Canad. J. Math. 3 (1951), 495–502; D. M. Gordon and B. Schmidt, A survey of the
multiplier conjecture, Des. Codes Cryptogr. 78(1) (2016), 221–236, Conjecture 1.2) is the statement
that for every nontrivial (`1 < k < v - 1`) `(v, k, λ)` difference set `D` in a finite abelian group,
every prime `ℓ` that divides the order `n = k - λ` and does not divide `v` is a multiplier of `D`. -/
def MultiplierConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (v k lam : ℕ),
    IsDifferenceSet D v k lam → 1 < k → k + 1 < v →
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k - lam → ¬ ℓ ∣ v → IsMultiplier ℓ D

section Counting

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The pairs `(a, b)` with `a - b = g` correspond to the elements `a` with `a - g` in `D`. -/
private lemma diffCount_eq_card_filter (D : Finset G) (g : G) :
    diffCount D g = (D.filter fun a => a - g ∈ D).card := by
  unfold diffCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, h⟩ := hp
    refine ⟨ha, ?_⟩
    have hab : a - g = b := by rw [← h, sub_sub_cancel]
    rw [hab]; exact hb
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : a = a')
    simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
    have hbb : b = b' := sub_right_injective (hp.2.trans hp'.2.symm)
    rw [hbb]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine ⟨(a, a - g), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha.1, ha.2⟩, sub_sub_cancel a g⟩

end Counting

namespace Koelsch

/-! ### The field `𝔽₂₅₆` on bit masks -/

/-- Fuelled carry-less multiplication of bit masks, reduced by `x⁸ + x⁴ + x³ + x² + 1` (`0x11d`).
It is a definition of its own so that the kernel can unfold it. -/
def gfMulAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | n + 1, acc, a, b =>
    let acc' := if b % 2 = 1 then acc ^^^ a else acc
    let a' := a <<< 1
    gfMulAux n acc' (if 256 ≤ a' then a' ^^^ 0x11d else a') (b >>> 1)

/-- Multiplication in `𝔽₂₅₆ = 𝔽₂[x] / (x⁸ + x⁴ + x³ + x² + 1)`, elements as bit masks `< 256`. -/
def gfMul (a b : ℕ) : ℕ := gfMulAux 8 0 a b

/-- The relative trace `𝔽₂₅₆ → 𝔽₁₆`, `y ↦ y + y ^ 16`. -/
def gfTrace (y : ℕ) : ℕ :=
  let y2 := gfMul y y
  let y4 := gfMul y2 y2
  let y8 := gfMul y4 y4
  y ^^^ gfMul y8 y8

/-- The powers `γ ^ 0, …, γ ^ 254` of the generator `γ = x` of `𝔽₂₅₆ˣ`. -/
def gfPowers : List ℕ := List.iterate (fun y => gfMul y 2) 1 255

/-- **The set `R`.** The exponents `i < 255` with `Tr_{𝔽₂₅₆/𝔽₁₆}(γ ^ i) = 1`. -/
def expSet : List ℕ :=
  ((gfPowers.zip (List.range 255)).filter fun p => gfTrace p.1 = 1).map Prod.snd

/-! ### The group and the set -/

/-- The group `𝔽₃² × ℤ/85`. -/
abbrev G : Type := (ZMod 3 × ZMod 3) × ZMod 85

/-- The linear forms `f_1, …, f_4 : 𝔽₃² → 𝔽₃`, indexed from `0`; they have four different
kernels, the four lines of `𝔽₃²`. -/
def form : ℕ → ZMod 3 × ZMod 3 → ZMod 3
  | 0, u => u.1
  | 1, u => u.2
  | 2, u => u.1 + u.2
  | _, u => u.1 - u.2

/-- Membership in the difference set of the preprint, `D = ⋃_{i ∈ R, 1 ≤ j ≤ 4}
{(u, i + 17 j) : f_j u = i}`, with all the shifts `c_j` of the preprint equal to `0`. Here `j` runs
over `0, …, 3` and stands for `j + 1`. -/
def InD (x : G) : Prop :=
  ∃ i ∈ expSet, ∃ j ∈ [0, 1, 2, 3],
    x.2 = ((i + 17 * (j + 1) : ℕ) : ZMod 85) ∧ form j x.1 = (i : ZMod 3)

instance : DecidablePred InD := fun x => by unfold InD; infer_instance

/-- **The difference set of the preprint** for `p = 3`, `r = 2`, `m = 2`: `192` elements of `G`. -/
def D : Finset G := Finset.univ.filter InD

/-- The `64`-bit blocks of the membership table `mask`, least significant first. -/
def maskLimbs : List ℕ := [
    0x18b80a1e04440e00,
    0x000543118a224900,
    0x2540028400075080,
    0x0000000e92001522,
    0x8801431192125180,
    0x8470924600118498,
    0x01c003801249224a,
    0x00248000e0000444,
    0x920e0700788c2870,
    0x284920000124a8a1,
    0x942003142a480792,
    0x04903a3223c08542]

/-- The membership table of `D`: bit `a + 3 b + 9 y` of `mask` is set exactly when
`((a, b), y) ∈ D`. It was produced by a program; `mem_D_iff_testBit` is what makes it checked. -/
def mask : ℕ := maskLimbs.foldr (fun l m => l ||| m <<< 64) 0

/-- The index of an element of `G` in the table `mask`. -/
def idx (x : G) : ℕ := x.1.1.val + 3 * x.1.2.val + 9 * x.2.val

/-- The table lookup. -/
def inMask (x : G) : Bool := mask.testBit (idx x)

/-- **The table is the set `D`.** A finite check over the `765` elements of `G`. -/
theorem inD_iff_inMask : ∀ x : G, InD x ↔ inMask x = true := by decide +kernel

theorem mem_D_iff_inMask (x : G) : x ∈ D ↔ inMask x = true := by
  rw [D, Finset.mem_filter]
  exact ⟨fun h => (inD_iff_inMask x).1 h.2, fun h => ⟨Finset.mem_univ x, (inD_iff_inMask x).2 h⟩⟩

theorem card_G : Fintype.card G = 765 := by decide +kernel

theorem card_D : D.card = 192 := by
  have : D = Finset.univ.filter fun x => inMask x = true :=
    Finset.ext fun x => by simp [mem_D_iff_inMask]
  rw [this]
  decide +kernel

/-- **Every nonzero element of `G` has exactly `48` representations as a difference.** -/
theorem card_inter_eq : ∀ g : G, g ≠ 0 →
    (Finset.univ.filter fun a => inMask a = true ∧ inMask (a - g) = true).card = 48 := by
  decide +kernel

theorem diffCount_eq : ∀ g : G, g ≠ 0 → diffCount D g = 48 := by
  intro g hg
  rw [diffCount_eq_card_filter]
  have : D.filter (fun a => a - g ∈ D) =
      Finset.univ.filter fun a => inMask a = true ∧ inMask (a - g) = true :=
    Finset.ext fun a => by simp [mem_D_iff_inMask]
  rw [this]
  exact card_inter_eq g hg

/-- **`D` is a `(765, 192, 48)` difference set.** -/
theorem isDifferenceSet : IsDifferenceSet D 765 192 48 :=
  ⟨card_G, card_D, diffCount_eq⟩

/-- For every shift `g` some element `d` of `D` has `2 d - g ∉ D`. -/
theorem exists_not_mem : ∀ g : G, ∃ d : G, inMask d = true ∧ inMask (2 • d - g) = false := by
  decide +kernel

/-- **The prime `2` is not a multiplier of `D`.** -/
theorem not_isMultiplier_two : ¬ IsMultiplier 2 D := by
  rintro ⟨-, g, h⟩
  obtain ⟨d, hd, hd'⟩ := exists_not_mem g
  have hdD : d ∈ D := (mem_D_iff_inMask d).2 hd
  have h2 : 2 • d ∈ D.image (fun d => 2 • d) := Finset.mem_image_of_mem _ hdD
  rw [h] at h2
  obtain ⟨e, he, hed⟩ := Finset.mem_image.mp h2
  have hsub : 2 • d - g = e := by rw [← hed, add_sub_cancel_right]
  rw [hsub, ← Bool.not_eq_true, ← mem_D_iff_inMask] at hd'
  exact hd' he

end Koelsch

/-- **Refutation of the multiplier conjecture for abelian difference sets.** The `(765, 192, 48)`
difference set `Koelsch.D` of `(ℤ/3)² × ℤ/85` has order `n = 144`, and the prime `2` divides `n`,
does not divide `765`, and is not a multiplier of `D`. This is the smallest member of the family of
Kölsch, arXiv:2612.07668v1 (an unrefereed preprint of 4 December 2026), whose merged version is
arXiv:2612.09665 §2 (which gives the same parameters and an explicit description of the set); the finite
checks are done by the kernel on `Koelsch.D`, and the identity of that set with the paper's explicit set is
not checked in Lean. -/
theorem multiplierConjecture_refuted : ¬ MultiplierConjecture := by
  intro h
  exact Koelsch.not_isMultiplier_two
    (h Koelsch.G Koelsch.D 765 192 48 Koelsch.isDifferenceSet (by decide) (by decide) 2
      Nat.prime_two (by decide) (by decide))

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
