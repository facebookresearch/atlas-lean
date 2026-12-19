/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Order.OrderIsoNat
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The derived subgroup of a product of two abelian minimax groups

`productAbelianMinimaxDerivedMinimax_holds`
is Kourovka Notebook Problem 4.57(b).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted

/-- The subgroup `K` of `G` is minimax: it has a finite series `⊥ = H₀ ≤ H₁ ≤ ⋯ ≤ Hₙ = K`, each
term normal in the next, whose factors satisfy the maximal or the minimal condition on subgroups.
A factor `Hᵢ₊₁ / Hᵢ` satisfies the maximal (minimal) condition exactly when the interval
`[Hᵢ, Hᵢ₊₁]` of the subgroup lattice has no infinite ascending (descending) chain. -/
def IsMinimax {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H n = K ∧
    ∀ i < n, H i ≤ H (i + 1) ∧ ((H i).subgroupOf (H (i + 1))).Normal ∧
      (WellFoundedGT (Set.Icc (H i) (H (i + 1))) ∨ WellFoundedLT (Set.Icc (H i) (H (i + 1))))

/-- `G = AB` is the product of its subgroups `A` and `B`, with `A`, `B` abelian and minimax. -/
def IsProductOfAbelianMinimax {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
    (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ IsMinimax A ∧ IsMinimax B

/-- Kourovka 4.57(b) (N. F. Sesekin): if a group `G = AB` is the product of two abelian minimax
subgroups, then the derived subgroup of `G` is minimax. -/
def productAbelianMinimaxDerivedMinimax : Prop :=
  ∀ (G : Type) [Group G] (A B : Subgroup G), IsProductOfAbelianMinimax A B →
    IsMinimax (commutator G)

end MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted

end

namespace MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted

section Helpers

open scoped commutatorElement

variable {G : Type} [Group G]

/-- Swap the order of a factorization by inverting. -/
private lemma factor_swap {X Y : Subgroup G} (hfac : ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y)
    (g : G) : ∃ y ∈ Y, ∃ x ∈ X, g = y * x := by
  obtain ⟨x, hx, y, hy, h⟩ := hfac g⁻¹
  refine ⟨y⁻¹, Y.inv_mem hy, x⁻¹, X.inv_mem hx, ?_⟩
  rw [← mul_inv_rev, ← h, inv_inv]

/-- Conjugating `⁅a, b⁆` by an element of `X` (Itô's computation). -/
private lemma conj_left {X : Subgroup G} (hXc : ∀ x ∈ X, ∀ x' ∈ X, x * x' = x' * x)
    {a a₁ b b₂ a₂ : G} (ha : a ∈ X) (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X)
    (h : a₁ * b * a₁⁻¹ = b₂ * a₂) : a₁ * ⁅a, b⁆ * a₁⁻¹ = ⁅a, b₂⁆ := by
  have e1 : a₁ * ⁅a, b⁆ * a₁⁻¹ = ⁅a₁ * a * a₁⁻¹, a₁ * b * a₁⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have e2 : a₁ * a * a₁⁻¹ = a := by rw [hXc a₁ ha₁ a ha, mul_inv_cancel_right]
  have e3 : ⁅a, b₂ * a₂⁆ = ⁅a, b₂⁆ * (b₂ * ⁅a, a₂⁆ * b₂⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e1, e2, h, e3, commutatorElement_eq_one_iff_mul_comm.mpr (hXc a ha a₂ ha₂)]
  group

/-- Conjugating `⁅a, b⁆` by an element of `Y` (Itô's computation). -/
private lemma conj_right {Y : Subgroup G} (hYc : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' = y' * y)
    {a b b₁ a₃ b₃ : G} (hb : b ∈ Y) (hb₁ : b₁ ∈ Y) (hb₃ : b₃ ∈ Y)
    (h : b₁ * a * b₁⁻¹ = a₃ * b₃) : b₁ * ⁅a, b⁆ * b₁⁻¹ = ⁅a₃, b⁆ := by
  have e1 : b₁ * ⁅a, b⁆ * b₁⁻¹ = ⁅b₁ * a * b₁⁻¹, b₁ * b * b₁⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have e2 : b₁ * b * b₁⁻¹ = b := by rw [hYc b₁ hb₁ b hb, mul_inv_cancel_right]
  have e3 : ⁅a₃ * b₃, b⁆ = (a₃ * ⁅b₃, b⁆ * a₃⁻¹) * ⁅a₃, b⁆ := by
    simp only [commutatorElement_def]; group
  rw [e1, e2, h, e3, commutatorElement_eq_one_iff_mul_comm.mpr (hYc b₃ hb₃ b hb)]
  group

/-- Itô's theorem: if `G = XY` with `X` and `Y` abelian, then the commutators `⁅a, b⁆`
(`a ∈ X`, `b ∈ Y`) generate a normal abelian subgroup containing the derived subgroup; in
particular the derived subgroup of `G` is abelian. -/
private lemma ito {X Y : Subgroup G} (hXc : ∀ x ∈ X, ∀ x' ∈ X, x * x' = x' * x)
    (hYc : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' = y' * y) (hfac : ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y) :
    ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u := by
  set S : Set G := {c | ∃ a ∈ X, ∃ b ∈ Y, c = ⁅a, b⁆}
  -- `S` is closed under conjugation by `X` and by `Y`
  have hconjX : ∀ a₁ ∈ X, ∀ c ∈ S, a₁ * c * a₁⁻¹ ∈ S := by
    rintro a₁ ha₁ _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨b₂, hb₂, a₂, ha₂, h⟩ := factor_swap hfac (a₁ * b * a₁⁻¹)
    exact ⟨a, ha, b₂, hb₂, conj_left hXc ha ha₁ ha₂ h⟩
  have hconjY : ∀ b₁ ∈ Y, ∀ c ∈ S, b₁ * c * b₁⁻¹ ∈ S := by
    rintro b₁ hb₁ _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a₃, ha₃, b₃, hb₃, h⟩ := hfac (b₁ * a * b₁⁻¹)
    exact ⟨a₃, ha₃, b, hb, conj_right hYc hb hb₁ hb₃ h⟩
  have hconj : ∀ g : G, ∀ c ∈ S, g * c * g⁻¹ ∈ S := by
    intro g c hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hfac g
    have := hconjX x hx _ (hconjY y hy c hc)
    simpa [mul_assoc] using this
  -- elements of `S` commute pairwise
  have hcomm' : ∀ c ∈ S, ∀ a₁ ∈ X, ∀ b₁ ∈ Y, c * ⁅a₁⁻¹, b₁⁻¹⁆ = ⁅a₁⁻¹, b₁⁻¹⁆ * c := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ a₁ ha₁ b₁ hb₁
    obtain ⟨b₂, hb₂, a₂, ha₂, h₂⟩ := factor_swap hfac (a₁ * b * a₁⁻¹)
    obtain ⟨a₃, ha₃, b₃, hb₃, h₃⟩ := hfac (b₁ * a * b₁⁻¹)
    have k1 : a₁ * (b₁ * ⁅a, b⁆ * b₁⁻¹) * a₁⁻¹ = ⁅a₃, b₂⁆ := by
      rw [conj_right hYc hb hb₁ hb₃ h₃, conj_left hXc ha₃ ha₁ ha₂ h₂]
    have k2 : b₁ * (a₁ * ⁅a, b⁆ * a₁⁻¹) * b₁⁻¹ = ⁅a₃, b₂⁆ := by
      rw [conj_left hXc ha ha₁ ha₂ h₂, conj_right hYc hb₂ hb₁ hb₃ h₃]
    have k3 : (a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹ = (b₁ * a₁) * ⁅a, b⁆ * (b₁ * a₁)⁻¹ := by
      rw [← mul_assoc] at k1 k2
      simp only [mul_inv_rev, mul_assoc] at k1 k2 ⊢
      rw [k1, k2]
    rw [commutatorElement_def a₁⁻¹ b₁⁻¹, inv_inv, inv_inv]
    have k4 : ⁅a, b⁆ * (a₁⁻¹ * b₁⁻¹ * a₁ * b₁) * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) =
        a₁⁻¹ * b₁⁻¹ * a₁ * b₁ * ⁅a, b⁆ * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) := by
      have : (b₁ * a₁)⁻¹ * ((a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹) * (b₁ * a₁) = ⁅a, b⁆ := by
        rw [k3]; group
      calc ⁅a, b⁆ * (a₁⁻¹ * b₁⁻¹ * a₁ * b₁) * ((a₁ * b₁)⁻¹ * (b₁ * a₁))
          = ⁅a, b⁆ := by group
        _ = (b₁ * a₁)⁻¹ * ((a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹) * (b₁ * a₁) := this.symm
        _ = a₁⁻¹ * b₁⁻¹ * a₁ * b₁ * ⁅a, b⁆ * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) := by group
    exact mul_right_cancel k4
  have hcomm : ∀ c ∈ S, ∀ c' ∈ S, c * c' = c' * c := by
    rintro c hc _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    simpa using hcomm' c hc a₁⁻¹ (X.inv_mem ha₁) b₁⁻¹ (Y.inv_mem hb₁)
  -- The closure of `S`
  set N := Subgroup.closure S with hN
  have hNn : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem c hc => exact Subgroup.subset_closure (hconj g c hc)
    | one => simp
    | mul x y _ _ hx hy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact N.mul_mem hx hy
    | inv x _ hx =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact N.inv_mem hx
  have hNS : ∀ n ∈ N, ∀ c ∈ S, n * c = c * n := by
    intro n hn c hc
    have : N ≤ Subgroup.centralizer {c} := by
      rw [hN, Subgroup.closure_le]
      intro c' hc'
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      exact hcomm c hc c' hc'
    have := Subgroup.mem_centralizer_iff.mp (this hn) c rfl
    exact this.symm
  have hNc : ∀ n ∈ N, ∀ m ∈ N, n * m = m * n := by
    intro n hn m hm
    have : N ≤ Subgroup.centralizer {n} := by
      rw [hN, Subgroup.closure_le]
      intro c hc
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      exact hNS n hn c hc
    exact (Subgroup.mem_centralizer_iff.mp (this hm) n rfl)
  -- the derived subgroup lies in `N`
  have hle : commutator G ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    have hq : ∀ a ∈ X, ∀ b ∈ Y, Commute (a : G ⧸ N) (b : G ⧸ N) := by
      intro a ha b hb
      have : ((⁅a, b⁆ : G) : G ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩)
      change (QuotientGroup.mk' N) ⁅a, b⁆ = 1 at this
      rw [map_commutatorElement] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp this
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hfac g
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hfac h
    have hXq : Commute (a₁ : G ⧸ N) (a₂ : G ⧸ N) := by
      change ((a₁ * a₂ : G) : G ⧸ N) = ((a₂ * a₁ : G) : G ⧸ N); rw [hXc a₁ ha₁ a₂ ha₂]
    have hYq : Commute (b₁ : G ⧸ N) (b₂ : G ⧸ N) := by
      change ((b₁ * b₂ : G) : G ⧸ N) = ((b₂ * b₁ : G) : G ⧸ N); rw [hYc b₁ hb₁ b₂ hb₂]
    have hc : Commute ((a₁ * b₁ : G) : G ⧸ N) ((a₂ * b₂ : G) : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact ((hXq.mul_right (hq a₁ ha₁ b₂ hb₂)).mul_left
        ((hq a₂ ha₂ b₁ hb₁).symm.mul_right hYq))
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) ⁅_, _⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hc
  intro u hu v hv
  exact hNc u (hle hu) v (hle hv)

private def ChainCondition {L : Type*} [PartialOrder L] (a b : L) : Prop :=
  WellFoundedGT (Set.Icc a b) ∨ WellFoundedLT (Set.Icc a b)

private inductive Series {L : Type*} [PartialOrder L] (a : L) : L → Prop
  | refl : Series a a
  | step {b c : L} : Series a b → b ≤ c → ChainCondition b c → Series a c

private lemma Series.le {L : Type*} [PartialOrder L] {a b : L} (h : Series a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | step _ h _ ih => exact ih.trans h

private lemma Series.trans {L : Type*} [PartialOrder L] {a b c : L}
    (hab : Series a b) (hbc : Series b c) : Series a c := by
  induction hbc with
  | refl => exact hab
  | step _ hle hc ih => exact .step ih hle hc

private lemma ChainCondition.of_strictMono {L M : Type*} [PartialOrder L] [PartialOrder M]
    {a b : L} {c d : M} {f : Set.Icc a b → Set.Icc c d} (hf : StrictMono f)
    (h : ChainCondition c d) : ChainCondition a b := by
  rcases h with h | h
  · let := h
    exact Or.inl hf.dual.wellFoundedLT
  · let := h
    exact Or.inr hf.wellFoundedLT

private lemma Series.of_minimax {K : Subgroup G} (h : IsMinimax K) : Series ⊥ K := by
  obtain ⟨n, H, h0, hn, hH⟩ := h
  have aux (i : ℕ) (hi : i ≤ n) : Series ⊥ (H i) := by
    induction i with
    | zero => rw [h0]; exact .refl
    | succ i ih =>
      obtain ⟨hle, _, hw⟩ := hH i (by omega)
      exact .step (ih (by omega)) hle hw
  exact hn ▸ aux n le_rfl

private lemma Series.to_minimax {K : Subgroup G} (h : Series ⊥ K)
    (hc : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) : IsMinimax K := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => ⊥, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | @step J K hJ hle hw ih =>
    obtain ⟨n, H, h0, hn, hH⟩ := ih (fun x hx y hy => hc x (hle hx) y (hle hy))
    let F (i : ℕ) := if i ≤ n then H i else K
    refine ⟨n + 1, F, by simp [F, h0], by simp [F], fun i hi => ?_⟩
    by_cases h : i < n
    · have hi' : i + 1 ≤ n := by omega
      have e₁ : F i = H i := by dsimp [F]; split <;> simp_all
      have e₂ : F (i + 1) = H (i + 1) := by dsimp [F]; split <;> simp_all
      rw [e₁, e₂]
      exact hH i h
    · have he : i = n := by omega
      subst i
      have hn' : ¬ n + 1 ≤ n := by omega
      have e₁ : F n = J := by dsimp [F]; split <;> simp_all
      have e₂ : F (n + 1) = K := by dsimp [F]; split <;> simp_all
      rw [e₁, e₂]
      refine ⟨hle, ⟨fun x hx y => ?_⟩, hw⟩
      change (y : G) * (x : G) * (y : G)⁻¹ ∈ J
      rw [hc y y.2 x (hle hx), mul_inv_cancel_right]
      exact hx

private lemma ChainCondition.of_orderEmbedding {L M : Type*} [PartialOrder L] [PartialOrder M]
    (f : L ↪o M) {a b : L} (h : ChainCondition (f a) (f b)) : ChainCondition a b :=
  ChainCondition.of_strictMono
    (f := fun X => ⟨f X.1, f.monotone X.2.1, f.monotone X.2.2⟩)
    (fun _ _ hXY => f.strictMono hXY) h

private lemma Series.inf_right {L : Type*} [Lattice L] [IsModularLattice L] {a b : L}
    (h : Series a b) (c : L) : Series (a ⊓ c) (b ⊓ c) := by
  induction h with
  | refl => exact .refl
  | @step x y hx hxy hw ih =>
    refine .step ih (inf_le_inf_right _ hxy) ?_
    let f (X : Set.Icc (x ⊓ c) (y ⊓ c)) : Set.Icc x y :=
      ⟨X.1 ⊔ x, le_sup_right, sup_le (X.2.2.trans inf_le_left) hxy⟩
    apply ChainCondition.of_strictMono (f := f) _ hw
    intro X Y hXY
    refine lt_of_le_of_ne (sup_le_sup_right (show X.1 ≤ Y.1 from hXY.le) _) fun e => hXY.ne ?_
    have aux (Z : Set.Icc (x ⊓ c) (y ⊓ c)) : (Z.1 ⊔ x) ⊓ c = Z.1 := by
      rw [sup_inf_assoc_of_le _ (Z.2.2.trans inf_le_right), sup_eq_left.mpr Z.2.1]
    exact Subtype.ext ((aux X).symm.trans ((congrArg (· ⊓ c) (congrArg Subtype.val e)).trans
      (aux Y)))

private lemma Series.sup_right {L : Type*} [Lattice L] [IsModularLattice L] {a b : L}
    (h : Series a b) (c : L) : Series (a ⊔ c) (b ⊔ c) := by
  induction h with
  | refl => exact .refl
  | @step x y hx hxy hw ih =>
    refine .step ih (sup_le_sup_right hxy _) ?_
    let f (X : Set.Icc (x ⊔ c) (y ⊔ c)) : Set.Icc x y :=
      ⟨y ⊓ X.1, le_inf hxy (le_sup_left.trans X.2.1), inf_le_left⟩
    apply ChainCondition.of_strictMono (f := f) _ hw
    intro X Y hXY
    exact inf_strictMonoOn_Icc_sup (a := y) (b := c)
      (Set.mem_Icc.mpr ⟨le_sup_right.trans X.2.1, X.2.2⟩)
      (Set.mem_Icc.mpr ⟨le_sup_right.trans Y.2.1, Y.2.2⟩) hXY

private lemma Series.map_subgroup {P : Type} [Group P] {H K : Subgroup G}
    (h : Series H K) (f : G →* P) : Series (H.map f) (K.map f) := by
  induction h with
  | refl => exact .refl
  | @step L U hL hle hw ih =>
    refine .step ih (Subgroup.map_mono hle) ?_
    let g (X : Set.Icc (L.map f) (U.map f)) : Set.Icc L U :=
      ⟨X.1.comap f ⊓ U, le_inf (Subgroup.map_le_iff_le_comap.mp X.2.1) hle, inf_le_right⟩
    apply ChainCondition.of_strictMono (f := g) _ hw
    intro X Y hXY
    refine lt_of_le_of_ne (inf_le_inf_right _ (Subgroup.comap_mono hXY.le)) fun he => hXY.ne ?_
    have aux (Z : Set.Icc (L.map f) (U.map f)) : (Z.1.comap f ⊓ U).map f = Z.1 := by
      apply le_antisymm
      · exact (Subgroup.map_mono inf_le_left).trans (Subgroup.map_comap_le f Z.1)
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Z.2.2 hz
        exact ⟨u, ⟨hz, hu⟩, rfl⟩
    have he' := congrArg (fun Z : Set.Icc L U => Z.1.map f) he
    exact Subtype.ext ((aux X).symm.trans (he'.trans (aux Y)))

private lemma Series.comap_surjective {P : Type} [Group P] {H K : Subgroup P}
    (h : Series H K) (f : G →* P) (hf : Function.Surjective f) :
    Series (H.comap f) (K.comap f) := by
  induction h with
  | refl => exact .refl
  | @step L U hL hle hw ih =>
    refine .step ih (Subgroup.comap_mono hle) ?_
    let g (X : Set.Icc (L.comap f) (U.comap f)) : Set.Icc L U :=
      ⟨X.1.map f, ((Subgroup.map_comap_eq_self_of_surjective hf L).symm.le.trans
        (Subgroup.map_mono X.2.1)),
        Subgroup.map_le_iff_le_comap.mpr X.2.2⟩
    apply ChainCondition.of_strictMono (f := g) _ hw
    intro X Y hXY
    exact lt_of_le_of_ne (Subgroup.map_mono hXY.le) fun he => hXY.ne <|
      Subtype.ext (Subgroup.map_injective_of_ker_le f
        ((Subgroup.ker_le_comap f L).trans X.2.1) ((Subgroup.ker_le_comap f L).trans Y.2.1)
        (congrArg Subtype.val he))

private lemma Series.comap_injective {P : Type} [Group P] {H K : Subgroup P}
    (h : Series H K) (f : G →* P) (hf : Function.Injective f) (hK : K ≤ f.range) :
    Series (H.comap f) (K.comap f) := by
  induction h with
  | refl => exact .refl
  | @step L U hL hle hw ih =>
    refine .step (ih (hle.trans hK)) (Subgroup.comap_mono hle) ?_
    let g (X : Set.Icc (L.comap f) (U.comap f)) : Set.Icc L U :=
      ⟨X.1.map f, by
        have he : (L.comap f).map f = L := by
          rw [Subgroup.map_comap_eq, inf_eq_right.mpr (hle.trans hK)]
        exact he.ge.trans (Subgroup.map_mono X.2.1),
        Subgroup.map_le_iff_le_comap.mpr X.2.2⟩
    exact ChainCondition.of_strictMono (f := g)
      (fun _ _ hXY => (Subgroup.map_lt_map_iff_of_injective hf).mpr hXY) hw

private lemma Series.into_subgroup {K : Subgroup G} {H : Subgroup K}
    (h : Series ⊥ (H.map K.subtype)) : Series ⊥ H := by
  have hs := h.comap_injective K.subtype K.subtype_injective (Subgroup.map_le_range _ _)
  simpa [Subgroup.comap_map_eq_self_of_injective K.subtype_injective] using hs

private lemma product_series {P Q : Type} [CommGroup P] [CommGroup Q]
    (hP : Series (⊥ : Subgroup P) ⊤) (hQ : Series (⊥ : Subgroup Q) ⊤) :
    Series (⊥ : Subgroup (P × Q)) ⊤ := by
  let f : P →* P × Q := MonoidHom.inl P Q
  let g : Q →* P × Q := MonoidHom.inr P Q
  have hf := hP.map_subgroup f
  have hg := (hQ.map_subgroup g).sup_right f.range
  rw [Subgroup.map_bot, ← MonoidHom.range_eq_map] at hf
  rw [Subgroup.map_bot, bot_sup_eq, ← MonoidHom.range_eq_map] at hg
  apply (hf.trans hg).trans
  suffices g.range ⊔ f.range = ⊤ by rw [this]; exact .refl
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have ha : (a, 1) ∈ f.range := ⟨a, rfl⟩
  have hb : (1, b) ∈ g.range := ⟨b, rfl⟩
  have ha' : f.range ≤ g.range ⊔ f.range := le_sup_right
  have hb' : g.range ≤ g.range ⊔ f.range := le_sup_left
  simpa using (g.range ⊔ f.range).mul_mem (ha' ha) (hb' hb)

private lemma wellFounded_interval_trans {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c : L} (hab : a ≤ b) (hbc : b ≤ c) (h₁ : WellFoundedLT (Set.Icc a b))
    (h₂ : WellFoundedLT (Set.Icc b c)) : WellFoundedLT (Set.Icc a c) := by
  let := h₁
  let := h₂
  let f (x : Set.Icc a c) : Set.Icc a b × Set.Icc b c :=
    (⟨x.1 ⊓ b, le_inf x.2.1 hab, inf_le_right⟩, ⟨x.1 ⊔ b, le_sup_right, sup_le x.2.2 hbc⟩)
  refine StrictMono.wellFoundedLT (f := f) fun x y hxy => ?_
  exact strictMono_inf_prod_sup (z := b) hxy

private lemma fg_cover_of_wellFoundedGT {P : Type} [Group P] {L U : Subgroup P}
    (hLU : L ≤ U) (hw : WellFoundedGT (Set.Icc L U)) :
    ∃ F : Subgroup P, F.FG ∧ F ≤ U ∧ L ⊔ F = U := by
  let s : Set (Set.Icc L U) := {X | ∃ F : Subgroup P, F.FG ∧ X.1 = L ⊔ F}
  have hne : s.Nonempty := ⟨⟨L, le_rfl, hLU⟩, ⊥, Subgroup.FG.bot, by simp⟩
  obtain ⟨X, hX, hmax⟩ := hw.exists_maximal s hne
  obtain ⟨F, hF, hXF⟩ := hX
  have hFU : F ≤ U := le_sup_right.trans (hXF ▸ X.2.2)
  refine ⟨F, hF, hFU, le_antisymm (sup_le hLU hFU) fun x hx => ?_⟩
  let Y : Set.Icc L U :=
    ⟨L ⊔ (F ⊔ Subgroup.zpowers x), le_sup_left,
      sup_le hLU (sup_le hFU (Subgroup.zpowers_le.mpr hx))⟩
  have hxfg : (Subgroup.zpowers x).FG := by
    refine (Subgroup.fg_iff _).mpr ⟨{x}, le_antisymm ?_ ?_, Set.finite_singleton _⟩
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact Subgroup.mem_zpowers x
    · rw [Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_singleton x)
  have hY : Y ∈ s := ⟨_, hF.sup hxfg, rfl⟩
  have hXY : X ≤ Y := by
    change X.1 ≤ L ⊔ (F ⊔ Subgroup.zpowers x)
    rw [hXF]
    exact sup_le_sup_left le_sup_left _
  have he : Y ≤ X := hmax hY hXY
  rw [← hXF]
  have h₁ : Subgroup.zpowers x ≤ F ⊔ Subgroup.zpowers x := le_sup_right
  have h₂ : F ⊔ Subgroup.zpowers x ≤ Y.1 := le_sup_right
  exact he (h₂ (h₁ (Subgroup.mem_zpowers x)))

private lemma Series.exists_fg {P : Type} [CommGroup P] {U : Subgroup P}
    (h : Series ⊥ U) : ∃ F : Subgroup P, F.FG ∧ F ≤ U ∧ WellFoundedLT (Set.Icc F U) := by
  induction h with
  | refl => exact ⟨⊥, Subgroup.FG.bot, le_rfl, inferInstance⟩
  | @step L U hL hLU hw ih =>
    obtain ⟨F, hF, hFL, hD⟩ := ih
    rcases hw with hU | hU
    · obtain ⟨T, hT, hTU, hLT⟩ := fg_cover_of_wellFoundedGT hLU hU
      refine ⟨F ⊔ T, hF.sup hT, sup_le (hFL.trans hLU) hTU, ?_⟩
      let := hD
      let f (X : Set.Icc (F ⊔ T) U) : Set.Icc F L :=
        ⟨L ⊓ X.1, le_inf hFL (le_sup_left.trans X.2.1), inf_le_left⟩
      apply StrictMono.wellFoundedLT (f := f)
      intro X Y hXY
      have hX : X.1 ∈ Set.Icc T (L ⊔ T) := ⟨le_sup_right.trans X.2.1, hLT ▸ X.2.2⟩
      have hY : Y.1 ∈ Set.Icc T (L ⊔ T) := ⟨le_sup_right.trans Y.2.1, hLT ▸ Y.2.2⟩
      exact inf_strictMonoOn_Icc_sup hX hY hXY
    · exact ⟨F, hF, hFL.trans hLU, wellFounded_interval_trans hFL hLU hD hU⟩

private lemma torsion_of_wellFoundedLT {P : Type} [Group P] (hw : WellFoundedLT (Subgroup P))
    (x : P) : IsOfFinOrder x := by
  by_contra hinf
  let F (n : ℕ) := Subgroup.zpowers (x ^ (2 ^ n : ℕ))
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hw.exists_minimal (Set.range F) ⟨F 0, 0, rfl⟩
  have hp : x ^ (2 ^ (n + 1) : ℕ) = (x ^ (2 ^ n : ℕ)) ^ 2 := by rw [pow_succ, pow_mul]
  have hs : F (n + 1) ≤ F n := by
    change Subgroup.zpowers (x ^ (2 ^ (n + 1) : ℕ)) ≤ F n
    rw [hp, Subgroup.zpowers_le]
    exact (F n).pow_mem (Subgroup.mem_zpowers _) _
  have he := hmin (Set.mem_range_self (n + 1)) hs
  have hm := he (Subgroup.mem_zpowers (x ^ (2 ^ n : ℕ)))
  change x ^ (2 ^ n : ℕ) ∈ Subgroup.zpowers (x ^ (2 ^ (n + 1) : ℕ)) at hm
  have h0 : orderOf (x ^ (2 ^ n : ℕ)) = 0 := by
    have hn : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
    rw [orderOf_pow' (x := x) hn, orderOf_eq_zero hinf, Nat.zero_div]
  rw [hp, mem_zpowers_pow_iff, h0] at hm
  norm_num at hm

private lemma pow_mem_of_wellFounded_interval {P : Type} [CommGroup P] {F : Subgroup P}
    (hw : WellFoundedLT (Set.Icc F (⊤ : Subgroup P))) (x : P) : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ F := by
  let q := QuotientGroup.mk' F
  let := hw
  have hi : StrictMono (fun H : Subgroup (P ⧸ F) =>
      (⟨H.comap q, by simpa [q] using Subgroup.ker_le_comap q H, le_top⟩ :
        Set.Icc F (⊤ : Subgroup P))) := by
    intro H K hHK
    exact lt_of_le_of_ne (Subgroup.comap_mono hHK.le)
      (fun he => hHK.ne (Subgroup.comap_injective (QuotientGroup.mk'_surjective F)
        (congrArg Subtype.val he)))
  have ht := torsion_of_wellFoundedLT hi.wellFoundedLT (q x)
  refine ⟨orderOf (q x), orderOf_pos_iff.mpr ht, ?_⟩
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow, pow_orderOf_eq_one]

@[instance_reducible]
private noncomputable def cocycleRing {P : Type} [CommGroup P] {M : Type} [AddCommGroup M]
    (δ : P → M) (hδ : Function.Surjective δ) (ρ : P →* Multiplicative (AddAut M))
    (hc : ∀ p q, δ (p * q) = δ p + (Multiplicative.toAdd (ρ p)) (δ q)) :
    NonUnitalCommRing M := by
  let act (p : P) (x : M) := (Multiplicative.toAdd (ρ p)) x
  let m (x y : M) := act (Classical.choose (hδ x)) y - y
  have sym (p q : P) : act p (δ q) - δ q = act q (δ p) - δ p := by
    have he := (hc p q).symm.trans ((congrArg δ (mul_comm p q)).trans (hc q p))
    change δ p + act p (δ q) = δ q + act q (δ p) at he
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm (δ p), add_comm (δ q)] using he
  have hm (p : P) (y : M) : m (δ p) y = act p y - y := by
    obtain ⟨q, rfl⟩ := hδ y
    dsimp only [m]
    rw [sym, Classical.choose_spec (hδ (δ p)), sym]
  have hcomm (x y : M) : m x y = m y x := by
    obtain ⟨p, rfl⟩ := hδ x
    obtain ⟨q, rfl⟩ := hδ y
    rw [hm, hm, sym]
  have hleft (x y z : M) : m x (y + z) = m x y + m x z := by
    dsimp only [m, act]
    rw [map_add]
    abel
  have hright (x y z : M) : m (x + y) z = m x z + m y z := by
    rw [hcomm (x + y), hleft, hcomm z x, hcomm z y]
  have hassoc (x y z : M) : m (m x y) z = m x (m y z) := by
    obtain ⟨p, rfl⟩ := hδ x
    obtain ⟨q, rfl⟩ := hδ y
    have hxy : δ (p * q) = δ p + δ q + m (δ p) (δ q) := by
      rw [hc, hm]
      change δ p + act p (δ q) = _
      abel
    have he := hm (p * q) z
    rw [hxy, hright, hright, hm p, hm q] at he
    rw [hm p (m (δ q) z), hm q z]
    have hmact : act (p * q) z = act p (act q z) := by
      dsimp only [act]
      rw [map_mul]
      rfl
    rw [hmact] at he
    change _ = (Multiplicative.toAdd (ρ p)) (act q z - z) - (act q z - z)
    rw [map_sub]
    change _ = act p (act q z) - act p z - (act q z - z)
    calc
      m (m (δ p) (δ q)) z
        = ((act p z - z) + (act q z - z) + m (m (δ p) (δ q)) z) -
            ((act p z - z) + (act q z - z)) := by abel
      _ = _ := by rw [he]; abel
  exact
    { (inferInstance : AddCommGroup M) with
      mul := m
      mul_assoc := hassoc
      mul_comm := hcomm
      zero_mul := fun x => by change m 0 x = 0; rw [hcomm]; simp [m, act]
      mul_zero := fun x => by change m x 0 = 0; simp [m, act]
      left_distrib := hleft
      right_distrib := hright }

private lemma cocycleRing_mul {P : Type} [CommGroup P] {M : Type} [AddCommGroup M]
    (δ : P → M) (hδ : Function.Surjective δ) (ρ : P →* Multiplicative (AddAut M))
    (hc : ∀ p q, δ (p * q) = δ p + (Multiplicative.toAdd (ρ p)) (δ q)) (p q : P) :
    letI := cocycleRing δ hδ ρ hc
    δ p * δ q = (Multiplicative.toAdd (ρ p)) (δ q) - δ q := by
  let r := Classical.choose (hδ (δ p))
  have hr : δ r = δ p := Classical.choose_spec (hδ (δ p))
  change (Multiplicative.toAdd (ρ r)) (δ q) - δ q = _
  have sym (a b : P) :
      (Multiplicative.toAdd (ρ a)) (δ b) - δ b =
        (Multiplicative.toAdd (ρ b)) (δ a) - δ a := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    have he := (hc a b).symm.trans ((congrArg δ (mul_comm a b)).trans (hc b a))
    simpa only [add_comm (δ a), add_comm (δ b)] using he
  rw [sym r q, hr, sym q p]

private lemma int_isJacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  have hmax {p : ℕ} (hp : p.Prime) : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  rcases Ideal.isPrime_int_iff.mp hP with rfl | ⟨p, hp, rfl⟩
  · apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
      (show x.natAbs + 1 ≠ 1 by have := Int.natAbs_ne_zero.mpr hne; omega)
    have hm := Submodule.mem_sInf.mp hx (Ideal.span ({(p : ℤ)} : Set ℤ)) ⟨bot_le, hmax hp⟩
    have hd' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.mem_span_singleton.mp hm))
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hd').mp hd))
  · have := hmax hp
    exact Ideal.jacobson_eq_self_of_isMaximal

section RadicalIdeal

variable {R : Type} [CommRing R]

private def circle (J : Ideal R) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk J).toMonoidHom).ker

private lemma mem_circle {J : Ideal R} {u : Rˣ} : u ∈ circle J ↔ (u : R) - 1 ∈ J := by
  change Units.map (Ideal.Quotient.mk J).toMonoidHom u = 1 ↔ _
  rw [← Units.val_inj]
  change Ideal.Quotient.mk J (u : R) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk J), ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

private lemma circle_mono {I J : Ideal R} (h : I ≤ J) : circle I ≤ circle J :=
  fun _ hx => mem_circle.mpr (h (mem_circle.mp hx))

private lemma circle_reflects_le {I J : Ideal R} {K : Ideal R}
    (hI : I ≤ K) (hK : K ≤ Ring.jacobson R) (h : circle I ≤ circle J) : I ≤ J := by
  intro x hx
  have hu : IsUnit (x + 1) :=
    Ideal.isUnit_of_sub_one_mem_jacobson _ (by simpa using hK (hI hx))
  obtain ⟨u, hu⟩ := hu
  have huI : u ∈ circle I := mem_circle.mpr (by simpa [hu] using hx)
  have := mem_circle.mp (h huI)
  simpa [hu] using this

private lemma unitization_jacobson_of_series {K : Ideal R}
    (hrepr : ∀ x : R, ∃ z : ℤ, x - (z : R) ∈ K)
    (hK : K ≤ Ring.jacobson R) (h : Series ⊥ (circle K)) : IsJacobsonRing R := by
  have := int_isJacobson
  obtain ⟨F, hF, hFK, hWF⟩ := h.exists_fg
  let H := circle K
  let F' := F.subgroupOf H
  have hmap : F'.map H.subtype = F := by
    change (F.comap H.subtype).map H.subtype = F
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype, inf_eq_right.mpr hFK]
  obtain ⟨s, hs, hfinite⟩ := (Subgroup.fg_iff _).mp hF
  let T := Algebra.adjoin ℤ (((↑) : Rˣ → R) '' s ∪ ((fun u : Rˣ => (↑u⁻¹ : R)) '' s))
  have : Algebra.FiniteType ℤ T :=
    .adjoin_of_finite ((hfinite.image _).union (hfinite.image _))
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ℤ)
  have hp (x : H) : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ F' := by
    let e := Subgroup.MapSubtype.orderIso H
    let := hWF
    have hstrict : StrictMono (fun Q : Set.Icc F' (⊤ : Subgroup H) =>
        (⟨(e Q.1).1, by rw [← hmap]; exact Subgroup.map_mono Q.2.1, (e Q.1).2⟩ :
          Set.Icc F H)) := by
      intro X Y hXY
      exact (Subgroup.map_lt_map_iff_of_injective H.subtype_injective).mpr hXY
    exact pow_mem_of_wellFounded_interval hstrict.wellFoundedLT x
  have hmem (u : Rˣ) (hu : u ∈ F) : (u : R) ∈ T := by
    rw [← hs] at hu
    have ha : ∀ v ∈ Subgroup.closure s, (v : R) ∈ T ∧ (↑v⁻¹ : R) ∈ T := by
      intro v hv
      induction hv using Subgroup.closure_induction with
      | mem v hv =>
        exact ⟨Algebra.subset_adjoin (Or.inl (Set.mem_image_of_mem _ hv)),
          Algebra.subset_adjoin (Or.inr (Set.mem_image_of_mem _ hv))⟩
      | one => simp
      | mul x y _ _ hx hy =>
        simpa using And.intro (T.mul_mem hx.1 hy.1) (T.mul_mem hy.2 hx.2)
      | inv x _ hx => simpa using And.intro hx.2 hx.1
    exact (ha u hu).1
  let : Algebra T R := T.toAlgebra
  have : Algebra.IsIntegral T R := ⟨fun x => by
    obtain ⟨z, hz⟩ := hrepr x
    have hu : IsUnit (x - (z : R) + 1) :=
      Ideal.isUnit_of_sub_one_mem_jacobson _ (by simpa using hK hz)
    obtain ⟨u, hu⟩ := hu
    let v : H := ⟨u, mem_circle.mpr (by simpa [hu] using hz)⟩
    obtain ⟨n, hn, hnF⟩ := hp v
    have hpow : (u : R) ^ n ∈ T := by
      rw [← Units.val_pow_eq_pow_val]
      exact hmem (u ^ n) hnF
    have hi : IsIntegral T (algebraMap T R (⟨(u : R) ^ n, hpow⟩ : T)) :=
      isIntegral_algebraMap
    have hint : IsIntegral T (u : R) := IsIntegral.of_pow hn hi
    have hz' : IsIntegral T (z : R) := isIntegral_algebraMap (x := (z : T))
    have h := (hint.sub isIntegral_one).add hz'
    convert h using 1
    rw [hu]
    abel⟩
  exact isJacobsonRing_of_isIntegral (R := T)

private lemma ideal_pow_eq_bot_of_wellFounded {K : Ideal R}
    (hw : WellFoundedLT (Set.Icc (⊥ : Ideal R) K)) (hK : K ≤ Ring.jacobson R) :
    IsNilpotent K := by
  let := hw
  let f (n : ℕ) : Set.Icc (⊥ : Ideal R) K :=
    ⟨K ^ (n + 1), bot_le, Ideal.pow_le_self (by omega)⟩
  have hf : Antitone f := fun i j hij => Ideal.pow_le_pow_right (by omega)
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hf
  have hstable : K ^ (n + 1) * K = K ^ (n + 1) := by
    rw [← pow_succ]
    exact (congrArg Subtype.val (hn _ (Nat.le_succ _))).symm
  refine ⟨n + 1, ?_⟩
  by_contra hne
  let s : Set (Set.Icc (⊥ : Ideal R) K) := {J | K ^ (n + 1) * J.1 ≠ ⊥}
  have hne' : s.Nonempty := ⟨⟨K, bot_le, le_rfl⟩, by simpa [s, hstable] using hne⟩
  obtain ⟨L, hL, hmin⟩ := hw.exists_minimal s hne'
  have hL' : ¬ K ^ (n + 1) * L.1 ≤ ⊥ := fun he => hL (le_bot_iff.mp he)
  rw [Ideal.mul_le] at hL'
  push Not at hL'
  obtain ⟨a, ha, x, hx, hax⟩ := hL'
  let J := Ideal.span ({x} : Set R)
  have hJL : J ≤ L.1 := (Ideal.span_singleton_le_iff_mem L.1).mpr hx
  let Y : Set.Icc (⊥ : Ideal R) K := ⟨K * J, bot_le, Ideal.mul_le_right.trans (hJL.trans L.2.2)⟩
  have hY : Y ∈ s := by
    change K ^ (n + 1) * (K * J) ≠ ⊥
    rw [← mul_assoc, hstable]
    intro he
    exact hax (he ▸ Ideal.mul_mem_mul ha (Ideal.subset_span (Set.mem_singleton x)))
  have hy : L ≤ Y := hmin hY (Ideal.mul_le_right.trans hJL)
  have hx' : x ∈ K * J := hy hx
  rw [Ideal.mem_mul_span_singleton] at hx'
  obtain ⟨y, hyK, hyx⟩ := hx'
  have hz : (1 - y) * x = 0 := by rw [sub_mul, one_mul, hyx, sub_self]
  have hu : IsUnit (1 - y) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    simpa using (Ring.jacobson R).neg_mem (hK hyK)
  have hx0 : x = 0 := hu.mul_left_cancel (by simpa using hz)
  exact hax (by simp [hx0])

private lemma circle_nilpotent {K : Ideal R} (hrepr : ∀ x : R, ∃ z : ℤ, x - (z : R) ∈ K)
    (hK : K ≤ Ring.jacobson R) (h : Series ⊥ (circle K)) : IsNilpotent K := by
  have := unitization_jacobson_of_series hrepr hK h
  have hnil : K ≤ nilradical R := by
    rw [nilradical, Ideal.radical_eq_jacobson]
    change K ≤ (⊥ : Ideal R).jacobson
    rwa [Ideal.jacobson_bot]
  obtain ⟨F, hF, hFK, hWF⟩ := h.exists_fg
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff _).mp hF
  let J := Ideal.span ((fun u : Rˣ => (u : R) - 1) '' s)
  have hJK : J ≤ K := Ideal.span_le.mpr <| by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_circle.mp (hFK (hs ▸ Subgroup.subset_closure hu))
  have hFJ : F ≤ circle J := by
    rw [← hs, Subgroup.closure_le]
    exact fun u hu => mem_circle.mpr (Ideal.subset_span (Set.mem_image_of_mem _ hu))
  obtain ⟨a, ha⟩ := ((Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (hfin.image _))).mpr (hJK.trans hnil) : IsNilpotent J)
  let q := Ideal.Quotient.mk J
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let f (L : Set.Icc (⊥ : Ideal (R ⧸ J)) (K.map q)) : Set.Icc F (circle K) :=
    ⟨circle (L.1.comap q),
      hFJ.trans (circle_mono (by
        intro x hx
        change q x ∈ L.1
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact L.1.zero_mem)),
      circle_mono (by
        have he := Ideal.comap_map_of_surjective q hq K
        have hker : RingHom.ker q = J := Ideal.mk_ker
        rw [← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hJK] at he
        exact (Ideal.comap_mono L.2.2).trans he.le)⟩
  let := hWF
  have hw := StrictMono.wellFoundedLT (f := f) (by
    intro L M hLM
    refine lt_of_le_of_ne (circle_mono (Ideal.comap_mono hLM.le)) fun he => hLM.ne ?_
    apply Subtype.ext
    apply Ideal.comap_injective_of_surjective q hq
    have aux (U : Set.Icc (⊥ : Ideal (R ⧸ J)) (K.map q)) : U.1.comap q ≤ K := by
      have e := Ideal.comap_map_of_surjective q hq K
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJK] at e
      exact (Ideal.comap_mono U.2.2).trans e.le
    have he' := congrArg Subtype.val he
    exact le_antisymm (circle_reflects_le (aux L) hK he'.le)
      (circle_reflects_le (aux M) hK he'.ge))
  have hqK : K.map q ≤ Ring.jacobson (R ⧸ J) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hy
    apply Ring.mem_jacobson_iff.mpr
    intro z
    obtain ⟨z, rfl⟩ := hq z
    simpa using ((Ring.mem_jacobson_iff.mp (hK hx)) z).map q
  obtain ⟨b, hb⟩ := ideal_pow_eq_bot_of_wellFounded hw hqK
  have hb' : K ^ b ≤ J := by
    rw [← Ideal.mk_ker (I := J), RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap,
      Ideal.map_pow, hb]
    exact le_rfl
  refine ⟨b * a, ?_⟩
  rw [pow_mul]
  exact le_bot_iff.mp ((pow_le_pow_left' hb' a).trans_eq ha)

private def additivePart (J : Ideal R) : Subgroup (Multiplicative R) :=
  J.toAddSubgroup.toSubgroup

private lemma circle_layer {J L : Ideal R} (hJL : J ≤ L) (hLJ : L * L ≤ J)
    (hL : L ≤ Ring.jacobson R) (hs : Series (circle J) (circle L)) :
    Series (additivePart J) (additivePart L) := by
  let C := circle L
  let q := Ideal.Quotient.mk J
  let q' := q.toAddMonoidHom.toMultiplicative
  let f : C →* Multiplicative (R ⧸ J) :=
    { toFun := fun u => Multiplicative.ofAdd (q ((u.1 : R) - 1))
      map_one' := by change q ((1 : R) - 1) = 0; simp
      map_mul' := fun u v => by
        change q ((u.1 : R) * (v.1 : R) - 1) = q ((u.1 : R) - 1) + q ((v.1 : R) - 1)
        have hm : q (((u.1 : R) - 1) * ((v.1 : R) - 1)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr <|
            hLJ (Ideal.mul_mem_mul (mem_circle.mp u.2) (mem_circle.mp v.2))
        have he : (u.1 : R) * (v.1 : R) - 1 =
            ((u.1 : R) - 1) * ((v.1 : R) - 1) + ((u.1 : R) - 1) + ((v.1 : R) - 1) := by
          ring
        rw [he, map_add, map_add, hm, zero_add] }
  have hmap (K : Ideal R) (hK : K ≤ L) :
      ((circle K).subgroupOf C).map f = (additivePart K).map q' := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huK : u.1 ∈ circle K := hu
      refine ⟨Multiplicative.ofAdd ((u.1 : R) - 1), ?_, rfl⟩
      change (u.1 : R) - 1 ∈ K
      exact mem_circle.mp huK
    · rintro ⟨x, hx, rfl⟩
      have hxK : Multiplicative.toAdd x ∈ K := hx
      have hu : IsUnit (Multiplicative.toAdd x + 1) :=
        Ideal.isUnit_of_sub_one_mem_jacobson _ (by simpa using hL (hK hxK))
      obtain ⟨u, hu⟩ := hu
      have hv : (u : R) - 1 = Multiplicative.toAdd x := by rw [hu, add_sub_cancel_right]
      have huK : u ∈ circle K := mem_circle.mpr (hv ▸ hxK)
      exact ⟨⟨u, circle_mono hK huK⟩, huK, congrArg (Multiplicative.ofAdd ∘ q) hv⟩
  have hC := hs.comap_injective C.subtype C.subtype_injective (by simp [C])
  change Series ((circle J).subgroupOf C) ((circle L).subgroupOf C) at hC
  have hS := hC.map_subgroup f
  rw [hmap J hJL, hmap L le_rfl] at hS
  have hq' : Function.Surjective q' := by
    intro x
    obtain ⟨y, hy⟩ := (Ideal.Quotient.mk_surjective (I := J)) x.toAdd
    exact ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd hy⟩
  have hT := hS.comap_surjective q' hq'
  have hker : q'.ker = additivePart J := by
    ext x
    change q x.toAdd = 0 ↔ x.toAdd ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, hker, sup_idem,
    sup_eq_left.mpr (fun _ hx => hJL hx)] at hT

private lemma additive_series_of_circle {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (h : Series ⊥ (circle I)) (hnil : IsNilpotent I) :
    Series ⊥ (additivePart I) := by
  obtain ⟨n, hn⟩ := hnil
  have hlayer (i : ℕ) : Series (additivePart (I ^ (i + 2))) (additivePart (I ^ (i + 1))) := by
    have hlow : I ^ (i + 2) ≤ I ^ (i + 1) := Ideal.pow_le_pow_right (by omega)
    have hu : I ^ (i + 1) ≤ I := Ideal.pow_le_self (by omega)
    have hs := h.inf_right (circle (I ^ (i + 1)))
    rw [bot_inf_eq, inf_eq_right.mpr (circle_mono hu)] at hs
    have hs' := hs.sup_right (circle (I ^ (i + 2)))
    rw [bot_sup_eq, sup_eq_left.mpr (circle_mono hlow)] at hs'
    refine circle_layer hlow ?_ (hu.trans hI) hs'
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)
  have hzero : I ^ (n + 1) = ⊥ := by rw [pow_succ, hn]; exact zero_mul I
  have aux (j : ℕ) : Series (additivePart (I ^ (j + 1))) (additivePart I) := by
    induction j with
    | zero => rw [Nat.zero_add, pow_one]; exact .refl
    | succ j ih => exact (hlayer j).trans ih
  have hb : additivePart (⊥ : Ideal R) = ⊥ := by ext x; rfl
  simpa only [hzero, hb] using aux n

end RadicalIdeal

private lemma series_of_surjective_cocycle {P M : Type} [CommGroup P] [AddCommGroup M]
    (hP : Series (⊥ : Subgroup P) ⊤) (δ : P → M) (hδ : Function.Surjective δ)
    (ρ : P →* Multiplicative (AddAut M))
    (hc : ∀ p q, δ (p * q) = δ p + (Multiplicative.toAdd (ρ p)) (δ q)) :
    Series (⊥ : Subgroup (Multiplicative M)) ⊤ := by
  let := cocycleRing δ hδ ρ hc
  let R := Unitization ℤ M
  let : CommRing R := inferInstanceAs (CommRing (Unitization ℤ M))
  let I : Ideal R := RingHom.ker (Unitization.fstHom ℤ M).toRingHom
  have hI (x : R) : x ∈ I ↔ x.fst = 0 := Iff.rfl
  have hδ1 : δ 1 = 0 := by
    have h := hc 1 1
    rw [one_mul, map_one] at h
    change δ 1 = δ 1 + δ 1 at h
    exact add_left_cancel (a := δ 1) (h.symm.trans (add_zero _).symm)
  let t : P →* R :=
    { toFun := fun p => 1 + (δ p : R)
      map_one' := by simp [hδ1]
      map_mul' := fun p q => by
        have hm := cocycleRing_mul δ hδ ρ hc p q
        have he : δ (p * q) = δ p + δ q + δ p * δ q := by rw [hc, hm]; abel
        change 1 + (δ (p * q) : R) = (1 + (δ p : R)) * (1 + (δ q : R))
        rw [he, Unitization.inr_add, Unitization.inr_add, Unitization.inr_mul]
        ring }
  let f : P →* Rˣ := MonoidHom.toHomUnits t
  have hf (p : P) : (f p : R) - 1 = (δ p : R) := by
    change 1 + (δ p : R) - 1 = _
    abel
  have hrange : f.range = circle I := by
    ext u
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_circle.mpr (by rw [hf, hI]; rfl)
    · intro hu
      have hfst := (hI _).mp (mem_circle.mp hu)
      obtain ⟨p, hp⟩ := hδ (((u : R) - 1).snd)
      refine ⟨p, Units.ext (sub_left_injective (b := (1 : R)) ?_)⟩
      beta_reduce
      rw [hf, hp]
      exact Unitization.ext hfst.symm rfl
  have hunit (x : R) (hx : x ∈ I) : IsUnit (x + 1) := by
    obtain ⟨p, hp⟩ := hδ x.snd
    have hrep : (δ p : R) = x := Unitization.ext ((hI _).mp hx).symm hp
    exact ⟨f p, by change 1 + (δ p : R) = x + 1; rw [hrep, add_comm]⟩
  have hJ : I ≤ Ring.jacobson R := by
    intro x hx
    exact Ring.mem_jacobson_iff.mpr fun y => hunit _ (I.mul_mem_right y hx)
  have hrep (x : R) : ∃ z : ℤ, x - (z : R) ∈ I := by
    refine ⟨x.fst, ?_⟩
    let π := (Unitization.fstHom ℤ M).toRingHom
    change π (x - (x.fst : R)) = 0
    rw [map_sub, map_intCast]
    exact sub_self x.fst
  have hs := hP.map_subgroup f
  rw [Subgroup.map_bot, ← MonoidHom.range_eq_map, hrange] at hs
  have h := additive_series_of_circle hJ hs (circle_nilpotent hrep hJ hs)
  let g := (Unitization.inrHom ℤ ℤ M).toAddMonoidHom.toMultiplicative
  have hg : Function.Injective g := Unitization.inr_injective
  have hgr : g.range = additivePart I := by
    ext x
    change (∃ z : Multiplicative M, g z = x) ↔ x.toAdd ∈ I
    exact ⟨by rintro ⟨z, rfl⟩; rfl, fun hx =>
      ⟨Multiplicative.ofAdd x.toAdd.snd, Unitization.ext ((hI _).mp hx).symm rfl⟩⟩
  have ht := h.comap_injective g hg hgr.ge
  rw [MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff g).mpr hg, ← hgr,
    MonoidHom.comap_range_self] at ht
  exact ht

end Helpers

@[expose] public section

/--
Resolved true: Zaitsev proves that if a group `G = AB` is the product of two abelian minimax
subgroups, then the derived subgroup of `G` is minimax; the Kourovka Archive records that both parts
of 4.57 were proved. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 4.57 (N. F. Sesekin); resolution: D. I. Zaitsev, Products of abelian groups, Algebra and
Logic 19 (1980), 94-106, Kourovka Archive of Solved Problems, Problem 4.57: Both parts were proved,
https://doi.org/10.1007/BF01669835.
-/
public theorem productAbelianMinimaxDerivedMinimax_holds :
    productAbelianMinimaxDerivedMinimax
    := by
      intro G _ A B h
      obtain ⟨hfac, hA, hB, hMA, hMB⟩ := h
      have hD := ito hA hB hfac
      let D := commutator G
      let : CommGroup A := { (inferInstance : Group A) with
        mul_comm := fun a b => Subtype.ext (hA a a.2 b b.2) }
      let : CommGroup B := { (inferInstance : Group B) with
        mul_comm := fun a b => Subtype.ext (hB a a.2 b b.2) }
      let : CommGroup D := { (inferInstance : Group D) with
        mul_comm := fun a b => Subtype.ext (hD a a.2 b b.2) }
      let q : G →* Group.Abelianization G := Group.Abelianization.of
      let k : A × B →* Group.Abelianization G :=
        (q.comp (A.subtype.comp (MonoidHom.fst A B))) /
          (q.comp (B.subtype.comp (MonoidHom.snd A B)))
      let P := k.ker
      have hAt : Series (⊥ : Subgroup A) ⊤ := .into_subgroup (by
        rw [Subgroup.map_top, Subgroup.range_subtype]
        exact .of_minimax hMA)
      have hBt : Series (⊥ : Subgroup B) ⊤ := .into_subgroup (by
        rw [Subgroup.map_top, Subgroup.range_subtype]
        exact .of_minimax hMB)
      have hP := (product_series hAt hBt).inf_right P
      rw [bot_inf_eq, top_inf_eq] at hP
      have hPt : Series (⊥ : Subgroup P) ⊤ :=
        Series.into_subgroup (by rwa [Subgroup.map_top, Subgroup.range_subtype])
      let δ (p : P) : Additive D :=
        Additive.ofMul ⟨(p.1.1 : G) * (p.1.2 : G)⁻¹, by
          change (p.1.1 : G) * (p.1.2 : G)⁻¹ ∈ commutator G
          rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker, map_mul, map_inv,
            ← div_eq_mul_inv]
          exact p.2⟩
      let a : P →* G := A.subtype.comp ((MonoidHom.fst A B).comp P.subtype)
      let ρ : P →* Multiplicative (AddAut (Additive D)) :=
        { toFun := fun p => Multiplicative.ofAdd (MulAut.conjNormal (a p)).toAdditive
          map_one' := by rw [map_one, map_one]; rfl
          map_mul' := fun p r => by rw [map_mul, map_mul]; rfl }
      have hδ : Function.Surjective δ := by
        intro x
        obtain ⟨a, ha, b, hb, he⟩ := hfac (x.toMul : G)
        let p : A × B := (⟨a, ha⟩, ⟨b⁻¹, B.inv_mem hb⟩)
        have hp : p ∈ P := by
          change q a / q b⁻¹ = 1
          rw [div_eq_mul_inv, map_inv, inv_inv, ← map_mul, ← he]
          exact (Group.Abelianization.ker_of G).ge x.toMul.2
        refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
        change a * b⁻¹⁻¹ = (x.toMul : G)
        rw [inv_inv, he]
      have hc (p r : P) : δ (p * r) = δ p + (Multiplicative.toAdd (ρ p)) (δ r) := by
        apply Subtype.ext
        change (p.1.1 : G) * (r.1.1 : G) * ((p.1.2 : G) * (r.1.2 : G))⁻¹ =
          ((δ p).toMul : G) * (↑(MulAut.conjNormal (a p) (δ r).toMul) : G)
        rw [hD _ (δ p).toMul.2 _ (MulAut.conjNormal (a p) (δ r).toMul).2,
          MulAut.conjNormal_apply]
        change _ = ((p.1.1 : G) * ((r.1.1 : G) * (r.1.2 : G)⁻¹) * (p.1.1 : G)⁻¹) *
          ((p.1.1 : G) * (p.1.2 : G)⁻¹)
        group
      have hs : Series (⊥ : Subgroup D) ⊤ := series_of_surjective_cocycle hPt δ hδ ρ hc
      have ht := hs.map_subgroup D.subtype
      rw [Subgroup.map_bot, Subgroup.map_top, Subgroup.range_subtype] at ht
      exact ht.to_minimax hD

end

end MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted
