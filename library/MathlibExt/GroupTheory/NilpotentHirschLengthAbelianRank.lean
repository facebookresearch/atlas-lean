/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.LinearAlgebra.SmithNormalForm

/-!
# Hirsch length versus ranks of abelian subgroups (Kourovka Notebook Problem 8.76)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.76 (John S.
Wilson). UnsolvedMath record UM-00700524 (`KOU-8.76`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Only the yes/no question is formalized; the request to describe the behaviour of `f(n)` is
open-ended. The torsion-free rank of an abelian group is the largest number of independent elements,
so "every abelian subgroup has torsion-free rank at most `n`" says that any `n + 1` pairwise
commuting elements are dependent (`AbelianSubgroupsRankLE`). The torsion-free rank (Hirsch length)
of a finitely generated nilpotent group is the number of infinite factors in a cyclic series (`1 =
G₀ ⊴ G₁ ⊴ ⋯ ⊴ Gₘ = G`, `Gᵢ₊₁ = Gᵢ⟨gᵢ⟩`), the same for every such series (`HirschLengthGE`). "Bounded
below by a quadratic" is stated as `f(n) ≥ c n²` for some `c > 0` and all large `n`, which is
equivalent to `f(n) ≥ q(n)` for all `n` for a quadratic `q` with positive leading coefficient;
`f(n)` is not used as a function, the target asserts the witnessing groups.

For `k = ⌊n/5⌋`, choose a binary bilinear map from two copies of a `k²`-dimensional space to a
`3k`-dimensional space. Counting rectangular blocks yields a map symmetric on no subspace of
dimension `2k`. Lift its coefficients to integers and use its alternating part as the cocycle of a
class-two group. Smith bases let us reduce an isotropic integral lattice modulo two without losing
rank. The coordinate flag has `k² + 3k` infinite cyclic factors, whereas any commuting family
lies in an abelian lattice of rank less than `2k + 3k`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NilpotentHirschLengthAbelianRankKourovka8Problem76Wanted

/-- Every abelian subgroup of `G` has torsion-free rank at most `n`: any `n + 1` pairwise commuting
elements `x₀, …, xₙ` are dependent, `x₀^{m₀} ⋯ xₙ^{mₙ} = 1` for some non-zero `m : Fin (n + 1) → ℤ`
(pairwise commuting elements generate an abelian subgroup, and the torsion-free rank of an abelian
group is the largest number of independent elements). -/
def AbelianSubgroupsRankLE (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ x : Fin (n + 1) → G, (∀ i j, Commute (x i) (x j)) →
    ∃ m : Fin (n + 1) → ℤ, m ≠ 0 ∧ (List.ofFn fun i => x i ^ m i).prod = 1

/-- `G` has a finite cyclic series `1 = G₀ ≤ G₁ ≤ ⋯ ≤ Gₘ = G`, each `Gᵢ` normal in
`Gᵢ₊₁ = Gᵢ ⊔ ⟨gᵢ⟩`, with at least `h` infinite factors (`Gᵢ` of infinite index in `Gᵢ₊₁`). For a
polycyclic group, e.g. a finitely generated nilpotent group, every cyclic series has the same
number of infinite factors, the Hirsch length, so this says that the Hirsch length is at least
`h`. -/
def HirschLengthGE (G : Type*) [Group G] (h : ℕ) : Prop :=
  ∃ (m : ℕ) (s : ℕ → Subgroup G) (g : ℕ → G), s 0 = ⊥ ∧ s m = ⊤ ∧
    (∀ i < m, ((s i).subgroupOf (s (i + 1))).Normal ∧ s (i + 1) = s i ⊔ Subgroup.zpowers (g i)) ∧
    ∃ t : Finset ℕ, t ⊆ Finset.range m ∧ h ≤ t.card ∧ ∀ i ∈ t, (s i).relIndex (s (i + 1)) = 0

/-- Kourovka 8.76 (J. S. Wilson), the quadratic lower bound: let `f(n)` be the largest torsion-free
rank of a finitely generated nilpotent group all of whose abelian subgroups have torsion-free rank
at most `n`. Then `f(n)` is bounded below by a quadratic in `n`: there is `c > 0` such that for all
large `n` some finitely generated nilpotent group with abelian subgroups of torsion-free rank at
most `n` has torsion-free rank at least `c n²`. -/
def nilpotentHirschLengthQuadraticLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, ∃ (G : Type) (_ : Group G), Group.FG G ∧
    Group.IsNilpotent G ∧ AbelianSubgroupsRankLE G n ∧
      ∃ h : ℕ, c * (n : ℝ) ^ 2 ≤ h ∧ HirschLengthGE G h

private abbrev Lattice (a : ℕ) := Fin a → ℤ
private abbrev Pairing (a b : ℕ) := Lattice a →ₗ[ℤ] Lattice a →ₗ[ℤ] Lattice b

private structure CentralGroup {a b : ℕ} (pair : Pairing a b) where
  x : Lattice a
  z : Lattice b

open scoped commutatorElement

variable {a b : ℕ}

private theorem coordinates_ext (pair : Pairing a b) {g h : CentralGroup pair}
    (hx : g.x = h.x) (hz : g.z = h.z) : g = h := by
  cases g
  cases h
  congr

private def skew (pair : Pairing a b) (x y : Lattice a) : Lattice b := pair x y - pair y x

@[simp] private theorem skew_add_left (pair : Pairing a b) (u v w : Lattice a) :
    skew pair (u + v) w = skew pair u w + skew pair v w := by simp [skew]; abel

@[simp] private theorem skew_add_right (pair : Pairing a b) (u v w : Lattice a) :
    skew pair u (v + w) = skew pair u v + skew pair u w := by simp [skew]; abel

private instance (pair : Pairing a b) : Group (CentralGroup pair) where
  mul g h := ⟨g.x + h.x, g.z + h.z + skew pair g.x h.x⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.x, -g.z⟩
  mul_assoc g h k := by
    apply coordinates_ext pair (add_assoc ..)
    change (g.z + h.z + skew pair g.x h.x) + k.z + skew pair (g.x + h.x) k.x =
      g.z + (h.z + k.z + skew pair h.x k.x) + skew pair g.x (h.x + k.x)
    rw [skew_add_left, skew_add_right]
    abel
  one_mul g := by
    apply coordinates_ext pair
    · exact zero_add _
    · change 0 + g.z + skew pair 0 g.x = g.z
      simp [skew]
  mul_one g := by
    apply coordinates_ext pair
    · exact add_zero _
    · change g.z + 0 + skew pair g.x 0 = g.z
      simp [skew]
  inv_mul_cancel g := by
    apply coordinates_ext pair
    · exact neg_add_cancel _
    · change -g.z + g.z + skew pair (-g.x) g.x = 0
      simp [skew]

private def projection (pair : Pairing a b) : CentralGroup pair →* Multiplicative (Lattice a) where
  toFun g := Multiplicative.ofAdd g.x
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem nilpotent (pair : Pairing a b) : Group.IsNilpotent (CentralGroup pair) := by
  have h₁ : (⊤ : Subgroup (CentralGroup pair)).lowerCentralSeries 1 ≤ (projection pair).ker := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g _ h _
    change projection pair ⁅g, h⁆ = 1
    rw [map_commutatorElement, (Commute.all _ _).commutator_eq]
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨2, le_bot_iff.mp ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro g hg h _
  have hx : g.x = 0 := h₁ hg
  apply Subgroup.mem_bot.mpr
  have hc : Commute g h := by
    apply coordinates_ext pair
    · exact add_comm ..
    · change g.z + h.z + skew pair g.x h.x = h.z + g.z + skew pair h.x g.x
      simp [skew, hx, add_comm]
  exact hc.commutator_eq

private def flag (pair : Pairing a b) (k : ℕ) : Subgroup (CentralGroup pair) where
  carrier := {g | (∀ j : Fin a, k ≤ b + j.val → g.x j = 0) ∧
    (∀ r : Fin b, k ≤ r.val → g.z r = 0)}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun j hj => ?_, fun r hr => ?_⟩
    · change g.x j + h.x j = 0
      rw [hg.1 j hj, hh.1 j hj, add_zero]
    · have hx : g.x = 0 := funext fun j => hg.1 j (by omega)
      change g.z r + h.z r + skew pair g.x h.x r = 0
      simp [hg.2 r hr, hh.2 r hr, hx, skew]
  inv_mem' {g} hg := by
    exact ⟨fun j hj => by change -g.x j = 0; rw [hg.1 j hj, neg_zero],
      fun r hr => by change -g.z r = 0; rw [hg.2 r hr, neg_zero]⟩

private theorem mem_flag (pair : Pairing a b) (k : ℕ) (g : CentralGroup pair) : g ∈ flag pair k ↔
    (∀ j : Fin a, k ≤ b + j.val → g.x j = 0) ∧
    (∀ r : Fin b, k ≤ r.val → g.z r = 0) := Iff.rfl

private theorem flag_mono (pair : Pairing a b) {k l : ℕ} (h : k ≤ l) : flag pair k ≤ flag pair l :=
  fun _ hg => ⟨fun j hj => hg.1 j (h.trans hj), fun r hr => hg.2 r (h.trans hr)⟩

private theorem flag_zero (pair : Pairing a b) : flag pair 0 = ⊥ :=
  le_bot_iff.mp fun _ hg => Subgroup.mem_bot.mpr <|
    coordinates_ext pair (funext fun j => hg.1 j (Nat.zero_le _))
      (funext fun r => hg.2 r (Nat.zero_le _))

private theorem flag_last (pair : Pairing a b) : flag pair (a + b) = ⊤ := by
  apply top_unique
  intro g _
  exact ⟨fun j hj => by omega, fun r hr => by omega⟩

private def readCoord (pair : Pairing a b) (g : CentralGroup pair) (k : ℕ) : ℤ :=
  if hk : k < b then g.z ⟨k, hk⟩ else if hj : k - b < a then g.x ⟨k - b, hj⟩ else 0

private def stepHom (pair : Pairing a b) (k : ℕ) : flag pair (k + 1) →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (readCoord pair g.val k)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change readCoord pair 1 k = 0
    unfold readCoord
    split <;> first | rfl | split <;> rfl
  map_mul' g h := by
    change readCoord pair (g.val * h.val) k = readCoord pair g.val k + readCoord pair h.val k
    by_cases hk : k < b
    · have hx : g.val.x = 0 := funext fun j => ((mem_flag pair _ _).mp g.property).1 j (by omega)
      simp only [readCoord, dite_eq_left hk]
      change g.val.z _ + h.val.z _ + skew pair g.val.x h.val.x _ = _
      simp [skew, hx]
    · by_cases hj : k - b < a <;> simp [readCoord, hk, hj]
      rfl

private theorem step_ker (pair : Pairing a b) (k : ℕ) :
    (flag pair k).subgroupOf (flag pair (k + 1)) = (stepHom pair k).ker := by
  ext g
  change g.val ∈ flag pair k ↔ readCoord pair g.val k = 0
  have h := (mem_flag pair _ _).mp g.property
  rw [mem_flag]
  constructor
  · intro h'
    unfold readCoord
    split <;> rename_i hk
    · exact h'.2 _ le_rfl
    · split <;> rename_i hj
      · exact h'.1 _ (by simp; omega)
      · rfl
  · intro hz
    refine ⟨fun j hj => ?_, fun r hr => ?_⟩
    · by_cases he : k = b + j.val
      · subst k; simpa [readCoord] using hz
      · exact h.1 j (by omega)
    · by_cases he : k = r.val
      · subst k; simpa [readCoord, r.isLt] using hz
      · exact h.2 r (by omega)

private theorem step_generator (pair : Pairing a b) (k : ℕ) (hk : k < a + b) :
    ∃ g : flag pair (k + 1), stepHom pair k g = Multiplicative.ofAdd 1 := by
  classical
  by_cases hz : k < b
  · let r : Fin b := ⟨k, hz⟩
    let g : CentralGroup pair := ⟨0, Pi.single r 1⟩
    have hg : g ∈ flag pair (k + 1) := by
      refine ⟨fun _ _ => rfl, fun j hj => ?_⟩
      have hne : j ≠ r := fun he => by subst j; simp [r] at hj
      exact Pi.single_eq_of_ne hne _
    exact ⟨⟨g, hg⟩, by change readCoord pair g k = 1; simp [readCoord, hz, g, r]⟩
  · let i : Fin a := ⟨k - b, by omega⟩
    let g : CentralGroup pair := ⟨Pi.single i 1, 0⟩
    have hg : g ∈ flag pair (k + 1) := by
      refine ⟨fun j hj => ?_, fun _ _ => rfl⟩
      have hne : j ≠ i := fun he => by subst j; dsimp [i] at hj; omega
      exact Pi.single_eq_of_ne hne _
    exact ⟨⟨g, hg⟩, by change readCoord pair g k = 1; simp [readCoord, hz, i.isLt, i, g]⟩

private theorem cyclic_step {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (f : K →* Multiplicative ℤ) (hker : H.subgroupOf K = f.ker) (g : K)
    (hg : f g = Multiplicative.ofAdd 1) :
    (H.subgroupOf K).Normal ∧ K = H ⊔ Subgroup.zpowers g.val ∧ H.relIndex K = 0 := by
  have hpow (t : Multiplicative ℤ) : f (g ^ t.toAdd) = t := by
    rw [map_zpow, hg]
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨hker ▸ inferInstance, le_antisymm ?_ (sup_le hle ((Subgroup.zpowers_le).mpr g.property)),
    ?_⟩
  · intro x hx
    let w : K := ⟨x, hx⟩
    let t := f w
    have hk : w / g ^ t.toAdd ∈ f.ker := by
      change f _ = 1
      rw [map_div, hpow]
      change f w / f w = 1
      simp
    rw [← hker] at hk
    have hm : (w / g ^ t.toAdd).val ∈ H ⊔ Subgroup.zpowers g.val :=
      (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g.val) hk
    have hp : (g ^ t.toAdd).val ∈ H ⊔ Subgroup.zpowers g.val :=
      (le_sup_right : Subgroup.zpowers g.val ≤ H ⊔ Subgroup.zpowers g.val)
        ((Subgroup.zpowers g.val).zpow_mem (Subgroup.mem_zpowers _) _)
    simpa only [← Subgroup.coe_mul, div_mul_cancel] using (H ⊔ Subgroup.zpowers g.val).mul_mem hm hp
  · change (H.subgroupOf K).index = 0
    rw [hker, Subgroup.index_ker, f.range_eq_top_of_surjective (fun t => ⟨_, hpow t⟩),
      Subgroup.card_top, Nat.card_eq_zero_of_infinite]

private theorem chain_exists (pair : Pairing a b) : ∃ g : ℕ → CentralGroup pair, ∀ i < a + b,
    ((flag pair i).subgroupOf (flag pair (i + 1))).Normal ∧
    flag pair (i + 1) = flag pair i ⊔ Subgroup.zpowers (g i) ∧
    (flag pair i).relIndex (flag pair (i + 1)) = 0 := by
  classical
  let u (i : ℕ) (hi : i < a + b) := (step_generator pair i hi).choose
  refine ⟨fun i => if hi : i < a + b then (u i hi).val else 1, fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact cyclic_step (flag_mono pair (Nat.le_succ i)) (stepHom pair i) (step_ker pair i) (u i hi)
    (step_generator pair i hi).choose_spec

private theorem hirsch (pair : Pairing a b) : HirschLengthGE (CentralGroup pair) (a + b) := by
  obtain ⟨g, hg⟩ := chain_exists pair
  exact ⟨a + b, flag pair, g, flag_zero pair, flag_last pair,
    fun i hi => ⟨(hg i hi).1, (hg i hi).2.1⟩,
    Finset.range _, le_rfl, by simp, fun i hi => (hg i (Finset.mem_range.mp hi)).2.2⟩

private theorem finitely_generated (pair : Pairing a b) : Group.FG (CentralGroup pair) := by
  classical
  obtain ⟨g, hg⟩ := chain_exists pair
  let S := Set.range (fun i : Fin (a + b) => g i.val)
  have hs (i : ℕ) (hi : i ≤ a + b) : flag pair i ≤ Subgroup.closure S := by
    induction i with
    | zero => rw [flag_zero]; exact bot_le
    | succ i ih =>
      rw [(hg i (by omega)).2.1]
      exact sup_le (ih (by omega)) <| Subgroup.zpowers_le.mpr <|
        Subgroup.subset_closure ⟨⟨i, by omega⟩, rfl⟩
  apply Group.fg_iff.mpr
  refine ⟨S, top_unique ?_, Set.finite_range _⟩
  simpa only [flag_last pair] using hs (a + b) le_rfl


-- The off-diagonal block count generalizes the fixed-dimensional argument in
-- `AbelianNormalGeneratorsPGroupKourovka20Problem75`.
private abbrev F := ZMod 2
private abbrev Binary (m : ℕ) := Fin m → F
private abbrev V (k : ℕ) := Binary (k * k)
private abbrev W (k : ℕ) := Binary (3 * k)
private abbrev U (k : ℕ) := Binary k
private abbrev Form (k : ℕ) := V k →ₗ[F] V k →ₗ[F] W k
private abbrev Block (k : ℕ) := U k →ₗ[F] U k →ₗ[F] W k
private abbrev Frame (k : ℕ) := (U k × U k) →ₗ[F] V k

-- On a subspace of dimension `2 * k`, the off-diagonal block of the alternating part
-- of a bilinear map can take any value.
private def blockMap {k : ℕ} (e : Frame k) : Form k →ₗ[F] Block k where
  toFun b := (b - b.flip).compl₁₂ (e.comp (.inl F (U k) (U k))) (e.comp (.inr F (U k) (U k)))
  map_add' a b := by
    ext x y i
    simp
    abel
  map_smul' r b := by
    ext x y i
    simp [mul_sub]

private theorem blockMap_surjective {k : ℕ} (e : Frame k) (he : Function.Injective e) :
    Function.Surjective (blockMap e) := by
  obtain ⟨l, hl⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  have h (x) : l (e x) = x := LinearMap.congr_fun hl x
  intro b
  refine ⟨b.compl₁₂ ((LinearMap.fst F (U k) (U k)).comp l)
    ((LinearMap.snd F (U k) (U k)).comp l), ?_⟩
  ext x y i
  simp [blockMap, h]

private theorem exists_form (k : ℕ) (hk : 0 < k) :
    ∃ b : Form k, ∀ e : Frame k, Function.Injective e → blockMap e b ≠ 0 := by
  classical
  by_contra! h
  choose e he hz using h
  -- Encode a form and an arbitrary block by the bad frame and a translated form.
  -- Applying the block map recovers the block, then subtraction recovers the form.
  let lift (f : Frame k) (t : Block k) := Function.invFun (blockMap f) t
  have hl (b : Form k) (t : Block k) : blockMap (e b) (lift (e b) t) = t :=
    Function.rightInverse_invFun (blockMap_surjective (e b) (he b)) t
  let encode (p : Form k × Block k) : Frame k × Form k := (e p.1, p.1 + lift (e p.1) p.2)
  have hinj : Function.Injective encode := by
    rintro ⟨a, s⟩ ⟨b, t⟩ hab
    obtain ⟨hf, hg⟩ := Prod.mk.inj hab
    change e a = e b at hf
    change a + lift (e a) s = b + lift (e b) t at hg
    have hs := congrArg (blockMap (e a)) hg
    rw [map_add, hz, hl, zero_add, hf, map_add, hz, hl, zero_add] at hs
    subst t
    rw [hf] at hg
    suffices a = b by rw [this]
    calc
      a = a + lift (e b) s - lift (e b) s := (add_sub_cancel_right a _).symm
      _ = b + lift (e b) s - lift (e b) s := congrArg (· - lift (e b) s) hg
      _ = b := add_sub_cancel_right b _
  have : Finite (Form k) := Module.finite_of_finite F
  have : Finite (Frame k) := Module.finite_of_finite F
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod, Nat.card_prod, mul_comm (Nat.card (Frame k))] at hc
  have hle := Nat.le_of_mul_le_mul_left hc (Nat.card_pos (α := Form k))
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Block k),
    Module.natCard_eq_pow_finrank (K := F) (V := Frame k)] at hle
  simp only [Block, Frame, U, V, W, Binary, Module.finrank_linearMap,
    Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Nat.card_zmod] at hle
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hle
  nlinarith [Nat.mul_pos (Nat.mul_pos hk hk) hk]

private theorem finrank_le_of_symmetric {k : ℕ} {b : Form k}
    (hb : ∀ e : Frame k, Function.Injective e → blockMap e b ≠ 0)
    (D : Submodule F (V k)) (hD : ∀ x ∈ D, ∀ y ∈ D, b x y = b y x) :
    Module.finrank F D < k + k := by
  by_contra! h
  have hr : Module.finrank F (U k × U k) ≤ Module.finrank F D := by
    simpa [U, Binary, Module.finrank_prod] using h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hr
  apply hb (D.subtype.comp f) (Subtype.val_injective.comp hf)
  apply LinearMap.ext₂
  intro x y
  exact sub_eq_zero.mpr (hD _ (f _).property _ (f _).property)


private def reduceVec {d : ℕ} (x : Lattice d) : Binary d := fun i => (x i : F)

private noncomputable def extendValues {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d : ℕ} (v : Fin d → M) : (Fin d → R) →ₗ[R] M := (Pi.basisFun R (Fin d)).constr R v

private theorem expand_map {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}
    (f : (Fin d → R) →ₗ[R] M) (x : Fin d → R) :
    f x = ∑ i, x i • f (Pi.basisFun R (Fin d) i) := by
  conv_lhs => rw [← (Pi.basisFun R (Fin d)).sum_repr x]
  simp

private theorem extendValues_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d : ℕ} (v : Fin d → M) (x : Fin d → R) :
    extendValues v x = ∑ i, x i • v i := by
  rw [expand_map (extendValues v) x]
  simp [extendValues]

private noncomputable def redFunctional {d : ℕ} (f : Lattice d →ₗ[ℤ] ℤ) : Binary d →ₗ[F] F :=
  extendValues fun i => (f (Pi.basisFun ℤ (Fin d) i) : F)

private theorem redFunctional_apply {d : ℕ} (f : Lattice d →ₗ[ℤ] ℤ) (x : Lattice d) :
    redFunctional f (reduceVec x) = (f x : F) := by
  rw [redFunctional, extendValues_apply, expand_map f x]
  simp [reduceVec, smul_eq_mul]

private theorem independent_reduction {d m : ℕ} (bs : Module.Basis (Fin m) ℤ (Lattice d)) :
    LinearIndependent F (fun i => reduceVec (bs i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := congrArg (redFunctional (bs.coord j)) hc
  simpa [map_sum, redFunctional_apply, Module.Basis.coord_apply, Finsupp.single_apply] using h

private noncomputable def liftForm {k : ℕ} (q : Form k) : Pairing (k * k) (3 * k) :=
  extendValues fun i => extendValues fun j r =>
    ((q (Pi.basisFun F _ i) (Pi.basisFun F _ j) r).val : ℤ)

private theorem liftForm_reduce {k : ℕ} (q : Form k) (x y : Lattice (k * k)) :
    reduceVec (liftForm q x y) = q (reduceVec x) (reduceVec y) := by
  funext r
  change ((liftForm q x y r : ℤ) : F) = _
  rw [liftForm, extendValues_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, extendValues_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [expand_map q (reduceVec x), LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_map (q (Pi.basisFun F _ i)) (reduceVec y)]
  simp [reduceVec, Finset.sum_apply]

-- Symmetry on generators extends to their span by linearity in each variable.
private theorem symmetric_span {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (q : M →ₗ[R] M →ₗ[R] N) (v : ι → M)
    (hv : ∀ i j, q (v i) (v j) = q (v j) (v i)) :
    ∀ x ∈ Submodule.span R (Set.range v), ∀ y ∈ Submodule.span R (Set.range v), q x y = q y x := by
  let alt := q - q.flip
  have oneVar (i : ι) : Submodule.span R (Set.range v) ≤ (alt (v i)).ker :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ sub_eq_zero.mpr (hv i j)
  intro x hx y hy
  have both : Submodule.span R (Set.range v) ≤ (alt.flip y).ker :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ oneVar i hy
  exact sub_eq_zero.mp (both hx)

private theorem integral_rank {k : ℕ} (q : Form k)
    (hq : ∀ e : Frame k, Function.Injective e → blockMap e q ≠ 0)
    (D : Submodule ℤ (Lattice (k * k)))
    (hD : ∀ x ∈ D, ∀ y ∈ D, liftForm q x y = liftForm q y x) :
    Module.finrank ℤ D < k + k := by
  classical
  obtain ⟨r, m, hrm, bs, ds, coeff, he, hne, _⟩ := D.exists_smith_normal_form_dvd_chain
  let u (i : Fin r) := bs (Fin.castLE hrm i)
  have hu (i j : Fin r) : liftForm q (u i) (u j) = liftForm q (u j) (u i) := by
    have hh := hD _ (ds i).property _ (ds j).property
    rw [he i, he j] at hh
    funext t
    have sm (s t : ℤ) (x y : Lattice (k * k)) :
        liftForm q (s • x) (t • y) = (s * t) • liftForm q x y := by
      rw [(liftForm q).map_smul, LinearMap.smul_apply, ((liftForm q) x).map_smul, smul_smul]
    rw [sm, sm, mul_comm (coeff j) (coeff i)] at hh
    have h := congrFun hh t
    change liftForm q (u i) (u j) t = liftForm q (u j) (u i) t
    apply mul_left_cancel₀ (mul_ne_zero (hne i) (hne j))
    dsimp [u]
    exact h
  let v (i : Fin r) := reduceVec (u i)
  have hv (i j : Fin r) : q (v i) (v j) = q (v j) (v i) := by
    simpa only [v, liftForm_reduce] using congrArg reduceVec (hu i j)
  have hli : LinearIndependent F v :=
    (independent_reduction bs).comp (Fin.castLE hrm) (Fin.castLE_injective _)
  have hd := finrank_le_of_symmetric hq _ (symmetric_span q v hv)
  rwa [finrank_span_eq_card hli, Fintype.card_fin, ← Fintype.card_fin r,
    ← Module.finrank_eq_card_basis ds] at hd

private theorem relation_prod {M G : Type*} [AddCommGroup M] [Group G]
    (f : Multiplicative M →* G) {d : ℕ} (v : Fin d → M) (c : Fin d → ℤ) :
    (List.ofFn fun i => f (Multiplicative.ofAdd (v i)) ^ c i).prod =
      f (Multiplicative.ofAdd (∑ i, c i • v i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    rw [ih (fun i => v i.succ) (fun i => c i.succ), ← map_zpow, ← map_mul]
    rfl

private theorem rank_bound {k n : ℕ} (q : Form k)
    (hq : ∀ e : Frame k, Function.Injective e → blockMap e q ≠ 0) (hn : 5 * k ≤ n) :
    AbelianSubgroupsRankLE (CentralGroup (liftForm q)) n := by
  classical
  let p := liftForm q
  intro x hx
  let v (i : Fin (n + 1)) := (x i).x
  let D := Submodule.span ℤ (Set.range v)
  have hs (i j : Fin (n + 1)) : p (v i) (v j) = p (v j) (v i) := by
    funext t
    have hh := congrArg (fun g : CentralGroup p => g.z t) (hx i j).eq
    change (x i).z t + (x j).z t + (p (v i) (v j) t - p (v j) (v i) t) =
      (x j).z t + (x i).z t + (p (v j) (v i) t - p (v i) (v j) t) at hh
    omega
  have hd := symmetric_span p v hs
  have hsmall := integral_rank q hq D hd
  let w (i : Fin (n + 1)) : D × Lattice (3 * k) :=
    (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩, (x i).z)
  have hind : ¬ LinearIndependent ℤ w := by
    intro hl
    obtain ⟨m, bs⟩ := D.basisOfPid (Pi.basisFun ℤ (Fin (k * k)))
    let : Module.Free ℤ D := Module.Free.of_basis bs
    let : Module.Finite ℤ D := Module.Finite.of_basis bs
    have hp : Module.finrank ℤ (D × Lattice (3 * k)) = Module.finrank ℤ D + 3 * k := by
      rw [Module.finrank_prod]
      simp [Lattice]
    have h : n + 1 ≤ Module.finrank ℤ (D × Lattice (3 * k)) := by
      simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank
    have h' := (h.trans_eq hp).trans_lt (Nat.add_lt_add_right hsmall (3 * k))
    omega
  rw [Fintype.linearIndependent_iff] at hind
  push Not at hind
  obtain ⟨c, hc, i, hi⟩ := hind
  let f : Multiplicative (D × Lattice (3 * k)) →* CentralGroup p := {
    toFun := fun g => ⟨g.toAdd.1.val, g.toAdd.2⟩
    map_one' := rfl
    map_mul' := fun g h => by
      apply coordinates_ext p
      · rfl
      · change g.toAdd.2 + h.toAdd.2 = _ + skew p _ _
        rw [skew, hd _ g.toAdd.1.property _ h.toAdd.1.property, sub_self, add_zero] }
  refine ⟨c, fun hzero => hi (congrFun hzero i), ?_⟩
  change (List.ofFn fun j => f (Multiplicative.ofAdd (w j)) ^ c j).prod = 1
  rw [relation_prod, hc]
  exact f.map_one

/--
Resolved true: the Kourovka Archive answers the question of 8.76 "Yes, it is", citing Milenteva, who
proves `f(n) ≥ (n² - 4)/8 + n` (zbMATH review Zbl 1057.20027): `f(n)` is bounded below by a
quadratic in `n`, i.e. for some `c > 0` and all large `n` there are finitely generated nilpotent
groups whose abelian subgroups have torsion-free rank at most `n` and whose torsion-free rank is at
least `c n²`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.76
(John S. Wilson); resolution: M. V. Milenteva, On the torsion-free ranks of finitely generated
nilpotent groups and of their abelian subgroups, J. Group Theory 7 (2004), no. 3, 403-408, main
theorem as stated in the zbMATH review Zbl 1057.20027 (A. I. Budkin): f(n) ≥ (n² - 4)/8 + n;
Kourovka Archive of Solved Problems, Problem 8.76: Yes, it is,
https://doi.org/10.1515/jgth.2004.015.
-/
public theorem nilpotentHirschLengthQuadraticLowerBound_holds :
    nilpotentHirschLengthQuadraticLowerBound := by
  refine ⟨1 / 100, by norm_num, Filter.eventually_atTop.mpr ⟨10, fun n hn => ?_⟩⟩
  let k := n / 5
  have hk : 0 < k := by dsimp [k]; omega
  have hk₁ : 5 * k ≤ n := by dsimp [k]; omega
  have hk₂ : n ≤ 10 * k := by dsimp [k]; omega
  obtain ⟨q, hq⟩ := exists_form k hk
  let p := liftForm q
  refine ⟨CentralGroup p, inferInstance, finitely_generated p, nilpotent p,
    rank_bound q hq hk₁, k * k + 3 * k, ?_, hirsch p⟩
  have h : (n : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hk₂
  have hh := mul_self_le_mul_self (by positivity : 0 ≤ (n : ℝ)) h
  push_cast
  nlinarith [show 0 ≤ (k : ℝ) by positivity]

end MathlibExt.GroupTheory.NilpotentHirschLengthAbelianRankKourovka8Problem76Wanted
