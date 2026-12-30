/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StochasticChoice.LuceRule
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Every Luce rule is an attribute rule

A random choice rule (`IsRandomChoiceRule`) gives the probability $\rho(B, A)$ of choosing an option
of a finite set $B$ from a finite nonempty menu $A$ of options. An attribute system describes the
options by attributes: a set $Z$ of attributes, an intensity $\eta^x_s \in \{0, 1, 2, \dots\}$ of
the attribute $x$ in the option $s$, and a value $w_x > 0$ of each attribute. Every option has
finitely many attributes and at least one, and two distinct attributes are not had by the same
options. The intensity of $x$ in a menu $A$ is $\eta^x(A) = \sum_{s \in A} \eta^x_s$, and $X(A)$ is
the set of attributes with $\eta^x(A) > 0$. The system represents $\rho$ when
$$\rho(\{s\}, A) = \sum_{x \in X(A)} \frac{w_x}{w(X(A))} \cdot \frac{\eta^x_s}{\eta^x(A)}$$
for every finite menu $A$ and every $s \in A$, with $w(X) = \sum_{x \in X} w_x$: an attribute of the
menu is drawn with probability proportional to its value, then an option that has it, in proportion
to its intensity. A rule is an attribute rule when some attribute system represents it, and an
intensity is simple when its values are $0$ and $1$.

Every Luce rule (`IsLuceRule`), with values $v(s) > 0$ and
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite menu $A$ and every $s \in A$, is an
attribute rule. The options themselves serve as attributes, with $w = v$ and the simple intensity
$\eta^x_s = 1$ if $x = s$ and $0$ otherwise. Then $X(A) = A$, and for $s \in A$ the only nonzero
term of the representing sum is $v(s) / \sum_{t \in A} v(t)$.

The sums over attributes are taken over sets of attributes that are finite for an attribute system
and a finite menu; in general, a sum with infinitely many nonzero terms counts as $0$ (`finsum`).

* `intensity`: the intensity of an attribute in a menu.
* `IsAttributeSystem`, `AttributeRepresents`, `IsAttributeRule`, `IsSimpleIntensity`: attribute
  systems, the representation, attribute rules and simple intensities.
* `luce_attributeSystem`: the attribute system of a Luce rule.
* `isAttributeRule_of_isLuceRule`: every Luce rule is an attribute rule.

**Reading.** For three options of values $3$, $2$ and $1$, the system has one attribute for each
option. In the menu of the first two options, the attribute of the first is drawn with probability
$3/5$ and then the first option with probability $1$, so the first option is chosen with
probability $3/5$, as by the Luce rule.
-/

@[expose] public section

universe u

namespace Domains.Economics.StochasticChoice

open Finset

variable {S : Type u} {Z : Type u}

/-- **The intensity of an attribute in a menu.** For an intensity $\eta$ of attributes in options,
an attribute $x$ and a finite set $A$ of options, the number $\eta^x(A) = \sum_{s \in A} \eta^x_s$.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014). -/
def intensity (η : Z → S → ℕ) (x : Z) (A : Finset S) : ℕ :=
  ∑ s ∈ A, η x s

/-- **Attribute systems.** Let $Z$ be a set of attributes and $S$ a set of options, let
$w : Z \to \mathbb{R}$ be an attribute value and $\eta : Z \to S \to \mathbb{N}$ an attribute
intensity. The pair $(w, \eta)$ is an attribute system if $w_x > 0$ for every attribute $x$, every
option $s$ has a finite nonempty set $\{x : \eta^x_s > 0\}$ of attributes, and distinct attributes
$x \ne y$ are had by distinct sets $\{s : \eta^x_s > 0\}$ and $\{s : \eta^y_s > 0\}$ of options.
When $S$ is nonempty, $Z$ is then nonempty.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014), attribute sets, intensities and values. -/
structure IsAttributeSystem (w : Z → ℝ) (η : Z → S → ℕ) : Prop where
  pos : ∀ x, 0 < w x
  finite : ∀ s, {x | 0 < η x s}.Finite
  nonempty : ∀ s, {x | 0 < η x s}.Nonempty
  injective : ∀ x y, {s | 0 < η x s} = {s | 0 < η y s} → x = y

/-- **Representation of a rule by attributes.** Let $\rho$ assign a real number $\rho(B, A)$ to
every pair of finite sets of options; for a random choice rule and a nonempty menu $A$ it is the
probability that the choice from $A$ lies in $B$. An attribute value $w$ and an intensity $\eta$
represent $\rho$ if $\rho(\{s\}, A) = \sum_{x \in X(A)} (w_x / w(X(A))) (\eta^x_s / \eta^x(A))$ for
every finite menu $A$ and every $s \in A$. Here $X(A)$ is the set of attributes $x$ with
$\eta^x(A) > 0$, and $w(X(A)) = \sum_{x \in X(A)} w_x$. A sum over attributes with infinitely many
nonzero terms counts as $0$; for an attribute system and a finite menu the set $X(A)$ is finite.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014), the representation of attribute rules. -/
def AttributeRepresents (w : Z → ℝ) (η : Z → S → ℕ) (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∀ (A : Finset S) (s : S), s ∈ A →
    ρ {s} A = ∑ᶠ x ∈ {x | 0 < intensity η x A},
      w x / (∑ᶠ y ∈ {y | 0 < intensity η y A}, w y) * ((η x s : ℝ) / intensity η x A)

/-- **Attribute rules.** A rule $\rho$ on the finite menus of a set of options is an attribute rule
if some attribute system represents it, with attributes in the same universe as the options. Only
the numbers $\rho(\{s\}, A)$ with $s \in A$ matter, and no property of a random choice rule is
assumed.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014). -/
def IsAttributeRule (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∃ (Z : Type u) (w : Z → ℝ) (η : Z → S → ℕ), IsAttributeSystem w η ∧ AttributeRepresents w η ρ

/-- **Simple intensities.** An intensity $\eta$ of attributes in options is simple if
$\eta^x_s \in \{0, 1\}$ for every attribute $x$ and every option $s$.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014). -/
def IsSimpleIntensity (η : Z → S → ℕ) : Prop :=
  ∀ x s, η x s ≤ 1

variable [DecidableEq S]

-- The intensity of the attribute `x` in the system of a Luce rule: `1` at the object `x`.
private def luceIntensity (x s : S) : ℕ := if x = s then 1 else 0

-- In the system of a Luce rule, the menu `A` has the attribute `x` once when `x ∈ A`.
private theorem intensity_luceIntensity (x : S) (A : Finset S) :
    intensity luceIntensity x A = if x ∈ A then 1 else 0 := by
  simp only [intensity, luceIntensity]
  exact sum_ite_eq A x fun _ => 1

-- In the system of a Luce rule, the attributes of the menu `A` are its objects.
private theorem setOf_intensity_luceIntensity (A : Finset S) :
    {x | 0 < intensity luceIntensity x A} = (A : Set S) := by
  ext x
  simp only [Set.mem_ofPred_eq, intensity_luceIntensity]
  split_ifs with h <;> simp [h]

/-- **For values $v(s) > 0$ that represent a rule $\rho$ on the finite menus of a set of options as
a Luce rule, $\rho$ is represented by the attribute system whose attributes are the options, with
the values $w = v$ and the simple intensity $\eta^x_s = 1$ if $x = s$ and $0$ otherwise.** Here $v$
represents $\rho$ when $\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite menu $A$ and
every $s \in A$. No property of a random choice rule is used. The menu $A$ has the attributes
$X(A) = A$, and for $s \in A$ the only nonzero term of the representing sum is
$v(s) / \sum_{t \in A} v(t)$.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014); derived here for every rule represented by positive values. -/
theorem luce_attributeSystem {ρ : Finset S → Finset S → ℝ} {v : S → ℝ} (hv : ∀ s, 0 < v s)
    (h : LuceRepresents v ρ) :
    IsAttributeSystem v (fun x s => if x = s then 1 else 0) ∧
      IsSimpleIntensity (fun x s : S => if x = s then 1 else 0) ∧
      AttributeRepresents v (fun x s => if x = s then 1 else 0) ρ := by
  have hset : ∀ x : S, {s | 0 < (if x = s then 1 else 0 : ℕ)} = {x} := by
    intro x
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h, eq_comm]
  have hset' : ∀ s : S, {x | 0 < (if x = s then 1 else 0 : ℕ)} = {s} := by
    intro s
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h]
  refine ⟨⟨hv, fun s => ?_, fun s => ?_, fun x y hxy => ?_⟩, fun x s => ?_, fun A s hs => ?_⟩
  · rw [hset' s]
    exact Set.finite_singleton s
  · rw [hset' s]
    exact Set.singleton_nonempty s
  · rw [hset x, hset y] at hxy
    exact Set.singleton_injective hxy
  · dsimp only
    split_ifs <;> norm_num
  · change ρ {s} A = ∑ᶠ x ∈ {x | 0 < intensity luceIntensity x A},
      v x / (∑ᶠ y ∈ {y | 0 < intensity luceIntensity y A}, v y) *
        ((luceIntensity x s : ℝ) / intensity luceIntensity x A)
    rw [setOf_intensity_luceIntensity, finsum_mem_coe_finset, finsum_mem_coe_finset, h A s hs]
    set V := ∑ y ∈ A, v y
    rw [sum_eq_single_of_mem s hs fun x _ hxs => by simp [luceIntensity, hxs]]
    simp [luceIntensity, intensity_luceIntensity, hs]

omit [DecidableEq S] in
/-- **Every Luce rule on the finite menus of a set of options is an attribute rule.** Here a rule
$\rho$ is a Luce rule when there are values $v(s) > 0$ with
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite menu $A$ and every $s \in A$, and an
attribute rule when some attribute system represents it.

Source: in substance, F. Gul, P. Natenzon and W. Pesendorfer, Random choice as behavioral
optimization, Econometrica 82 (2014). -/
theorem isAttributeRule_of_isLuceRule {ρ : Finset S → Finset S → ℝ} (h : IsLuceRule ρ) :
    IsAttributeRule ρ := by
  classical
  obtain ⟨v, hv, hrep⟩ := h
  obtain ⟨h1, -, h3⟩ := luce_attributeSystem hv hrep
  exact ⟨S, v, _, h1, h3⟩

end Domains.Economics.StochasticChoice
