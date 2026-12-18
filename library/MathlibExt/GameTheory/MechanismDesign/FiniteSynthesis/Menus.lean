/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Search
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite menus of single-agent direct rules

A single-agent table `τ : T → E` assigns an entry to each reported type, and `U t e` is the
utility of type `t` for entry `e`. `IsTruthful U τ` is the one-agent specialization of
`MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible`
(`isTruthful_iff_isDSIC`). For a single-agent `Rule` of `FiniteSynthesis`, entries are its
`Contract`s and `U = payoff v ()`: a lottery together with the charge paid for it, valued as
expected value minus charge (`dsic_iff_isTruthful_toTable`). The outside option is an explicit
entry `out`, whose utility to each type must equal the outside-option utility
(`participatesAt_iff_isIR_toTable`), and the foundation's `objective` is the designer value of
the table (`objective_eq_designerValue_toTable`).

The menu of a table is its image. A selection `σ` is a choice from a menu `M` when each type gets
a utility-maximizing entry of `M`; ties are resolved by `σ`, which is part of the data.

## Main results

* `card_menu_le`, `card_menuWithOutside_le`, `menuWithOutside_eq_of_mem`: a finite table offers at
  most `|T|` entries, at most `|T| + 1` with the outside option, and `|T|` when it is already
  offered.
* `isChoice_menu_iff`, `isChoice_menuWithOutside_iff`: a table is truthful (and individually
  rational) iff each type's own entry maximizes its utility over the menu (with the outside
  option).
* `IsChoice.isTruthful_isIR`: any choice from a menu containing the outside option is a truthful,
  individually rational table whose menu is a subset.
* For a nonempty finite menu, `exists_isChoice_max` selects a utility maximizer with the highest
  designer score for each type. For a truthful table `τ` individually rational against `out`,
  `exists_isChoice_value_ge` selects from the table's image **augmented by the outside entry**
  (`menuWithOutside τ out`). With nonnegative weights, its `designerValue prior score` is at least
  the table's. The inequality needs no normalization; expected value also requires sum one.
* `card_menu_indicator`: with types the `2 ^ n` item vectors, the `|T|` bound is attained, so it is
  not polynomial in the number of items.

## Related menu APIs

`FiniteMenu.select` and `FiniteMenu.direct` in `FiniteMenuChoice.lean` select from an ordered
finite menu by utility, then seller payment, then label, and construct a quasilinear direct
mechanism. `Taxation.taxationPrinciple_iff` in `TaxationPrinciple.lean` characterizes
outcome-dependent prices at fixed rival reports. Those are quasilinear menu/price results;
this module instead treats arbitrary utilities `U : T → E → ℝ` and type-dependent designer
scores, with explicit finite table-image cardinality and outside-entry membership. The Rule
bridges specialize this abstract table API to lottery-and-signed-charge contracts; they do not
assert truthfulness separately in each lottery realization.

## References

* N. Nisan, *Introduction to mechanism design (for computer scientists)*, in *Algorithmic Game
  Theory*, Cambridge University Press, 2007, §9.5.1, Proposition 9.27 (menus and the taxation
  principle).
* M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
  Approximation*, arXiv:1604.06580v2, §1, Definitions 1.1–1.2 (menus and menu size).
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

open Convexity Finset

section Menu

variable {T E : Type*}

/-- A single-agent table is truthful when no type gains by reporting another type. -/
def IsTruthful (U : T → E → ℝ) (τ : T → E) : Prop :=
  ∀ t s, U t (τ s) ≤ U t (τ t)

/-- Individual rationality against the explicit outside entry `out` means
`∀ t, U t out ≤ U t (τ t)`: every type weakly prefers its assigned entry to the outside entry. -/
def IsIR (U : T → E → ℝ) (out : E) (τ : T → E) : Prop :=
  ∀ t, U t out ≤ U t (τ t)

/-- **Semantic bridge.** A single-agent table is truthful iff the direct mechanism with one
agent (indexed by `Unit`) is dominant-strategy incentive compatible. -/
theorem isTruthful_iff_isDSIC (U : T → E → ℝ) (τ : T → E) :
    IsTruthful U τ ↔ IsDominantStrategyIncentiveCompatible (ι := Unit) (Θ := fun _ ↦ T)
      (fun _ ↦ U) (fun θ ↦ τ (θ ())) := by
  constructor
  · intro h i θ s
    simpa [Function.update_eq_const_of_subsingleton, Function.const] using h (θ i) s
  · intro h t s
    simpa [Function.update_eq_const_of_subsingleton, Function.const] using h () (fun _ ↦ t) s

/-- A selection `σ` is a choice from the menu `M`: each type gets a utility-maximizing entry. -/
def IsChoice (U : T → E → ℝ) (M : Finset E) (σ : T → E) : Prop :=
  ∀ t, σ t ∈ M ∧ ∀ e ∈ M, U t e ≤ U t (σ t)

variable {U : T → E → ℝ}

/-- **Designer-preferred tie selection.** On a nonempty finite menu there is a choice that, at
every type, maximizes a given designer score among all utility-maximizing entries. -/
theorem exists_isChoice_max (score : T → E → ℝ) {M : Finset E} (hM : M.Nonempty) :
    ∃ σ, IsChoice U M σ ∧ ∀ σ', IsChoice U M σ' → ∀ t, score t (σ' t) ≤ score t (σ t) := by
  classical
  have key : ∀ t, ∃ e, (e ∈ M ∧ ∀ e' ∈ M, U t e' ≤ U t e) ∧
      ∀ e'', (e'' ∈ M ∧ ∀ e' ∈ M, U t e' ≤ U t e'') → score t e'' ≤ score t e := by
    intro t
    obtain ⟨e₀, he₀, hmax⟩ := M.exists_max_image (U t) hM
    have hA : (M.filter fun e ↦ ∀ e' ∈ M, U t e' ≤ U t e).Nonempty :=
      ⟨e₀, mem_filter.2 ⟨he₀, hmax⟩⟩
    obtain ⟨e, he, hbest⟩ := (M.filter fun e ↦ ∀ e' ∈ M, U t e' ≤ U t e).exists_max_image
      (score t) hA
    exact ⟨e, mem_filter.1 he, fun e'' he'' ↦ hbest e'' (mem_filter.2 he'')⟩
  choose σ hσ hbest using key
  exact ⟨σ, hσ, fun σ' hσ' t ↦ hbest t (σ' t) (hσ' t)⟩

theorem exists_isChoice {M : Finset E} (hM : M.Nonempty) : ∃ σ, IsChoice U M σ :=
  (exists_isChoice_max (U := U) (fun _ _ ↦ 0) hM).imp fun _ h ↦ h.1

variable [Fintype T] [DecidableEq E]

/-- The menu of a table: its image. -/
def menu (τ : T → E) : Finset E :=
  univ.image τ

/-- The menu with the outside-option entry added. -/
def menuWithOutside (τ : T → E) (out : E) : Finset E :=
  insert out (menu τ)

/-- **Menu size.** A finite single-agent table offers at most `|T|` entries. -/
theorem card_menu_le (τ : T → E) : (menu τ).card ≤ Fintype.card T :=
  card_image_le

/-- With the outside option, at most `|T| + 1` entries. -/
theorem card_menuWithOutside_le (τ : T → E) (out : E) :
    (menuWithOutside τ out).card ≤ Fintype.card T + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_menu_le τ) 1)

/-- An outside option already on the menu adds nothing. -/
theorem menuWithOutside_eq_of_mem {τ : T → E} {out : E} (h : out ∈ menu τ) :
    menuWithOutside τ out = menu τ :=
  insert_eq_of_mem h

theorem mem_menu_self (τ : T → E) (t : T) : τ t ∈ menu τ :=
  mem_image_of_mem τ (mem_univ t)

theorem mem_menuWithOutside_self (τ : T → E) (out : E) (t : T) : τ t ∈ menuWithOutside τ out :=
  mem_insert_of_mem (mem_menu_self τ t)

/-- A table is truthful iff each type's own entry maximizes its utility over the menu. -/
theorem isChoice_menu_iff (τ : T → E) : IsChoice U (menu τ) τ ↔ IsTruthful U τ := by
  constructor
  · intro h t s
    exact (h t).2 _ (mem_menu_self τ s)
  · intro h t
    refine ⟨mem_menu_self τ t, fun e he ↦ ?_⟩
    obtain ⟨s, -, rfl⟩ := mem_image.1 he
    exact h t s

/-- A table is truthful and individually rational iff each type's own entry maximizes its
utility over the menu with the outside option. -/
theorem isChoice_menuWithOutside_iff (τ : T → E) (out : E) :
    IsChoice U (menuWithOutside τ out) τ ↔ IsTruthful U τ ∧ IsIR U out τ := by
  constructor
  · intro h
    exact ⟨fun t s ↦ (h t).2 _ (mem_menuWithOutside_self τ out s),
      fun t ↦ (h t).2 _ (mem_insert_self _ _)⟩
  · rintro ⟨ht, hir⟩ t
    refine ⟨mem_menuWithOutside_self τ out t, fun e he ↦ ?_⟩
    rcases mem_insert.1 he with rfl | he
    · exact hir t
    · exact (isChoice_menu_iff (U := U) τ).2 ht t |>.2 e he

/-- Given a utility-maximizing choice `h : IsChoice U M σ` and an offered outside entry
`hout : out ∈ M`, the assigned table is truthful and satisfies `∀ t, U t out ≤ U t (σ t)`.
Its image with the outside entry is a subset of `M`, with
`(menuWithOutside σ out).card ≤ M.card`. Both premises are assumed for this full conjunction. -/
theorem IsChoice.isTruthful_isIR {M : Finset E} {σ : T → E} (h : IsChoice U M σ) {out : E}
    (hout : out ∈ M) :
    IsTruthful U σ ∧ IsIR U out σ ∧ menuWithOutside σ out ⊆ M ∧
      (menuWithOutside σ out).card ≤ M.card := by
  have hsub : menuWithOutside σ out ⊆ M := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact hout
    · obtain ⟨t, -, rfl⟩ := mem_image.1 he
      exact (h t).1
  exact ⟨fun t s ↦ (h t).2 _ (h s).1, fun t ↦ (h t).2 _ hout, hsub, card_le_card hsub⟩

/-- Raw weighted objective of the selected entries:
`designerValue prior score σ = ∑ t, prior t * score t (σ t)`.
This expression accepts arbitrary signed or unnormalized real weights. It is an expected value
when the weights are nonnegative and sum to one. -/
def designerValue (prior : T → ℝ) (score : T → E → ℝ) (σ : T → E) : ℝ :=
  ∑ t, prior t * score t (σ t)

/-- For a truthful table `τ` individually rational against `out`, and nonnegative weights
`hprior : ∀ t, 0 ≤ prior t`, `τ` is a choice from `menuWithOutside τ out`, whose cardinality is
at most `Fintype.card T + 1`. There exists a choice `σ` from that same menu which pointwise
maximizes `score` among all its utility-maximizing choices and satisfies
`designerValue prior score τ ≤ designerValue prior score σ`.
The inequality uses nonnegative weights, not normalization; signed weights need not preserve it. -/
theorem exists_isChoice_value_ge {τ : T → E} {out : E} (hτ : IsTruthful U τ)
    (hir : IsIR U out τ) (prior : T → ℝ) (hprior : ∀ t, 0 ≤ prior t) (score : T → E → ℝ) :
    IsChoice U (menuWithOutside τ out) τ ∧
      (menuWithOutside τ out).card ≤ Fintype.card T + 1 ∧
      ∃ σ, IsChoice U (menuWithOutside τ out) σ ∧
        (∀ σ', IsChoice U (menuWithOutside τ out) σ' → ∀ t, score t (σ' t) ≤ score t (σ t)) ∧
        designerValue prior score τ ≤ designerValue prior score σ := by
  have hτc := (isChoice_menuWithOutside_iff τ out).2 ⟨hτ, hir⟩
  obtain ⟨σ, hσ, hbest⟩ := exists_isChoice_max (U := U) score
    (M := menuWithOutside τ out) ⟨out, mem_insert_self _ _⟩
  exact ⟨hτc, card_menuWithOutside_le τ out, σ, hσ, hbest,
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hbest τ hτc t) (hprior t)⟩

end Menu

/-- **Exponential menus.** With `n` items and types the `2 ^ n` item vectors, the truthful table
that gives each type its own bundle (value `1` for the own bundle, `0` otherwise) has menu size
`2 ^ n`: the bound `|T|` is not polynomial in the number of items. -/
theorem card_menu_indicator (n : ℕ) :
    IsTruthful (fun t e : Fin n → Bool ↦ if e = t then (1 : ℝ) else 0) id ∧
      (menu (id : (Fin n → Bool) → (Fin n → Bool))).card = 2 ^ n := by
  refine ⟨fun t s ↦ ?_, ?_⟩
  · simp only [id]
    split_ifs <;> norm_num
  · simp [menu]

/-! ### Single-agent rules -/

section Rule

variable {S O : Type*}

/-- The table of a single-agent rule: the contract offered at each report. -/
def toTable (f : Rule (fun _ : Unit ↦ S) O) (s : S) : Contract Unit O :=
  f fun _ ↦ s

/-- A single-agent rule is dominant-strategy incentive compatible iff its table of contracts is
truthful for `payoff`. -/
theorem dsic_iff_isTruthful_toTable [Fintype O] (v : ∀ _ : Unit, S → O → ℝ)
    (f : Rule (fun _ : Unit ↦ S) O) :
    IsDominantStrategyIncentiveCompatible (payoff v) f ↔ IsTruthful (payoff v ()) (toTable f) := by
  constructor
  · intro h t s
    simpa +unfoldPartialApp
      [toTable, Function.update_eq_const_of_subsingleton, Function.const] using h () (fun _ ↦ t) s
  · intro h i θ s
    cases i
    change payoff v () (θ ()) (f (Function.update (fun _ ↦ θ ()) () s)) ≤
      payoff v () (θ ()) (f fun _ ↦ θ ())
    simpa +unfoldPartialApp
      [toTable, Function.update_eq_const_of_subsingleton, Function.const] using h (θ ()) s

/-- With an outside-option entry `c₀` valued at the outside option by every type, participation
of a single-agent rule is individual rationality of its table against `c₀`. -/
theorem participatesAt_iff_isIR_toTable [Fintype O] (v : ∀ _ : Unit, S → O → ℝ)
    (out : ∀ _ : Unit, S → ℝ) (c₀ : Contract Unit O) (hc : ∀ s, payoff v () s c₀ = out () s)
    (f : Rule (fun _ : Unit ↦ S) O) :
    ParticipatesAt v (some out) f ↔ IsIR (payoff v ()) c₀ (toTable f) := by
  constructor
  · intro h s
    rw [hc]
    exact h () fun _ ↦ s
  · intro h i θ
    cases i
    have := h (θ ())
    rw [hc] at this
    exact this

/-- The single-agent objective equals `designerValue` on `toTable f`, with type weight
`p.weights (fun _ => s)` and contract score
`(∑ o, c.1.weights o * g (fun _ => s) o) + w (fun _ => s) () * c.2 ()`.
The normalized prior `p` weights the lottery-averaged outcome score plus the weighted signed
charge exactly once. This is equality for every real rule and score/charge-weight functions. -/
theorem objective_eq_designerValue_toTable [Fintype S] [Fintype O]
    (p : StdSimplex ℝ (Reports fun _ : Unit ↦ S)) (g : Reports (fun _ : Unit ↦ S) → O → ℝ)
    (w : Reports (fun _ : Unit ↦ S) → Unit → ℝ) (f : Rule (fun _ : Unit ↦ S) O) :
    objective p g w f = designerValue (fun s ↦ p.weights fun _ ↦ s)
      (fun s c ↦ (∑ o, c.1.weights o * g (fun _ ↦ s) o) + w (fun _ ↦ s) () * c.2 ())
      (toTable f) := by
  rw [objective, designerValue]
  exact Fintype.sum_equiv (Equiv.funUnique Unit S) _ _ fun r ↦ by simp [toTable]

end Rule

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
