/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.TotallyBlocked
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Impossibility domains for the aggregation of binary evaluations

A society $N$ (finite and nonempty) aggregates profiles of feasible evaluations
$x \in X^N$, for a set $X \subseteq \{0, 1\}^m$, into a feasible evaluation. An aggregator is
independent of irrelevant alternatives (IIA) if it decides each issue from the individual positions
on that issue alone, Paretian if it adopts every unanimously held evaluation, and dictatorial if it
always adopts one individual's evaluation. Following Dokow and Holzman, $X$ is an impossibility
domain if every IIA and Paretian aggregator is dictatorial, for every society. This module proves
their characterization: for $m \ge 1$ and non-degenerate $X$, the impossibility domains are the
totally blocked sets that are not affine subspaces of $\mathbb{F}_2^m$.

## Main definitions

* `IsIIA`, `IsParetian`, `IsDictatorial`: properties of an aggregator `f : (N → X) → X`.
* `IsImpossibilityDomain`: every IIA and Paretian aggregator, for every finite nonempty society,
  is dictatorial.

## Main results

* `isImpossibilityDomain_iff`: Dokow and Holzman's characterization.
* `exists_eq_image_add_iff`: the affine subspaces of $\mathbb{F}_2^m$ are the nonempty sets closed
  under sums of three elements.
* `exists_isMIPE_of_notMem`, `exists_isMIPE_of_not_isFeasibleEval`, `IsMIPE.exists_mem_update`:
  minimally infeasible restrictions, and the feasible evaluations at distance one from a minimally
  infeasible one.

## Implementation notes

* Positions are `Fin 2`, as in main's `TotallyBlocked`, with addition modulo $2$. Following
  Dokow and Holzman, a linear subspace of $\mathbb{F}_2^m$ is a nonempty subset closed under
  addition, the only scalars being $0$ and $1$: an additive subgroup of `Fin m → Fin 2`.
* Societies are types `N : Type` with `[Fintype N] [Nonempty N]`, and a profile is a function
  `N → X`.
* The "only if" direction builds Dokow and Holzman's aggregators: for two individuals when some
  vertex of $G_X$ cannot reach another (Claim 3.6), and the sum of the evaluations of three
  individuals when $X$ is closed under sums of three elements (Claim 3.7, with
  `exists_eq_image_add_iff`, Proposition 2.1).
* The "if" direction follows Claims 3.1–3.5. A coalition $S$ wins position $u$ on issue $j$ if
  every profile in which exactly the members of $S$ hold $u$ on $j$ gives $u$ on $j$. Claim 3.1 and
  total blockedness make winning independent of the issue and the position, Claims 3.2 and 3.3
  give a winning singleton, and Claims 3.4 and 3.5 make winning monotone unless $X$ is an affine
  subspace.
* Claim 3.5's conclusion, closure under sums of three elements, comes from a parity argument
  derived here, in place of the source's linear equations. Under the claim's hypothesis, every
  partial evaluation at an even distance from a minimally infeasible one is again minimally
  infeasible (the source's first step, iterated). For $a, b, c \in X$ and a minimally infeasible
  restriction of $a + b + c$ to a set $K$ of issues, each of $a$, $b$, $c$ then differs from
  $a + b + c$ on an odd number of issues of $K$, while the three numbers add up to an even one.

## References

* E. Dokow and R. Holzman, "Aggregation of binary evaluations", Journal of Economic Theory
  145(2) (2010), 495–511 (the published version, read on R. Holzman's page at the Technion):
  Section 2 (pp. 498–501), Proposition 2.1 (p. 500), Theorem 2.2 (p. 501) and Section 3,
  Claims 3.1–3.7 (pp. 503–506).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.BinaryAggregation

variable {m : ℕ}

/-! ### Aggregators -/

section Aggregators

variable {X : Set (Fin m → Fin 2)} {N : Type*}

/-- **Independence of irrelevant alternatives for aggregators of binary evaluations.** For a set
$X \subseteq \{0, 1\}^m$ of feasible evaluations of $m$ issues and a society $N$, an aggregator
$f : X^N \to X$ is independent of irrelevant alternatives (IIA) if for every issue $j$ and all
profiles $x, y \in X^N$ with $x^i_j = y^i_j$ for every individual $i \in N$, the social positions
agree: $f(x)_j = f(y)_j$.

Source: introduced here, for the IIA aggregators of E. Dokow and R. Holzman, "Aggregation of
binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511 (the published version),
Section 2 (p. 498), which are defined there for a finite nonempty society $N$ and a nonempty set
$X$ of evaluations of a nonempty set of $m$ issues. -/
def IsIIA (f : (N → X) → X) : Prop :=
  ∀ (j : Fin m) (x y : N → X), (∀ i, (x i : Fin m → Fin 2) j = (y i : Fin m → Fin 2) j) →
    (f x : Fin m → Fin 2) j = (f y : Fin m → Fin 2) j

/-- **Paretian aggregator of binary evaluations.** For a set $X \subseteq \{0, 1\}^m$ of feasible
evaluations and a society $N$, an aggregator $f : X^N \to X$ is Paretian if $f(x) = z$ for every
profile $x \in X^N$ in which every individual holds the same evaluation $z$, that is, $x^i = z$ for
every $i \in N$.

Source: introduced here, for the Paretian aggregators of E. Dokow and R. Holzman, "Aggregation of
binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511 (the published version),
Section 2 (p. 498), which are defined there for a finite nonempty society $N$ and a nonempty set
$X$ of evaluations of a nonempty set of $m$ issues. -/
def IsParetian (f : (N → X) → X) : Prop :=
  ∀ (x : N → X) (z : X), (∀ i, x i = z) → f x = z

/-- **Dictatorial aggregator of binary evaluations.** For a set $X \subseteq \{0, 1\}^m$ of feasible
evaluations and a society $N$, an aggregator $f : X^N \to X$ is dictatorial if some individual
$d \in N$ has $f(x) = x^d$ for every profile $x \in X^N$.

Source: introduced here, for the dictatorial aggregators of E. Dokow and R. Holzman, "Aggregation
of binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511 (the published version),
Section 2 (p. 498), which are defined there for a finite nonempty society $N$ and a nonempty set
$X$ of evaluations of a nonempty set of $m$ issues. -/
def IsDictatorial (f : (N → X) → X) : Prop :=
  ∃ d : N, ∀ x, f x = x d

end Aggregators

/-- **Impossibility domain for binary aggregation.** A set $X \subseteq \{0, 1\}^m$ of feasible
evaluations of $m$ issues is an impossibility domain if for every finite nonempty society $N$, every
aggregator $f : X^N \to X$ that is independent of irrelevant alternatives and Paretian is
dictatorial. Here $f$ is independent of irrelevant alternatives if $f(x)_j = f(y)_j$ whenever the
profiles $x, y$ agree on issue $j$ for every individual, Paretian if $f(x) = z$ whenever every
individual holds the evaluation $z$, and dictatorial if some individual $d$ has $f(x) = x^d$ for
every profile $x$.

Source: introduced here, for the impossibility domains of E. Dokow and R. Holzman, "Aggregation of
binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511 (the published version),
Section 2 (p. 499), which are defined there for a nonempty set $X$ of evaluations of a nonempty set
of $m$ issues. -/
def IsImpossibilityDomain (X : Set (Fin m → Fin 2)) : Prop :=
  ∀ (N : Type) [Fintype N] [Nonempty N] (f : (N → X) → X), IsIIA f → IsParetian f →
    IsDictatorial f

/-! ### Affine subspaces of `𝔽₂^m` -/

-- In characteristic two, a sum of an element with itself vanishes.
private theorem fin_two_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem add_add_self (x w : Fin m → Fin 2) : x + w + w = x := by
  funext j
  change x j + w j + w j = x j
  rw [add_assoc, fin_two_add_self, add_zero]

private theorem self_add_add (x w : Fin m → Fin 2) : x + x + w = w := by
  funext j
  change x j + x j + w j = w j
  rw [fin_two_add_self, zero_add]

-- A set of the form `L + w`, for an additive subgroup `L` (a linear subspace of `𝔽₂^m`), is
-- closed under sums of three elements, and conversely a nonempty set closed under sums of three
-- elements is of that form (Dokow–Holzman, Proposition 2.1).
theorem exists_eq_image_add_iff (X : Set (Fin m → Fin 2)) :
    (∃ (L : AddSubgroup (Fin m → Fin 2)) (w : Fin m → Fin 2), X = (· + w) '' (L : Set _)) ↔
    X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x + y + z ∈ X := by
  constructor
  · rintro ⟨L, w, rfl⟩
    refine ⟨⟨0 + w, 0, L.zero_mem, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    refine ⟨a + b + c, L.add_mem (L.add_mem ha hb) hc, ?_⟩
    funext j
    change a j + b j + c j + w j = a j + w j + (b j + w j) + (c j + w j)
    have : w j + w j = 0 := fin_two_add_self (w j)
    calc a j + b j + c j + w j = a j + b j + c j + w j + (w j + w j) := by rw [this, add_zero]
      _ = _ := by abel
  · rintro ⟨⟨w, hw⟩, hX⟩
    let L : AddSubgroup (Fin m → Fin 2) :=
      { carrier := {v | v + w ∈ X}
        add_mem' := by
          intro a b ha hb
          have h := hX _ ha _ hb w hw
          have h' : a + w + (b + w) + w = a + b + w := by
            funext j
            change a j + w j + (b j + w j) + w j = a j + b j + w j
            have : w j + w j = 0 := fin_two_add_self (w j)
            calc a j + w j + (b j + w j) + w j = a j + b j + w j + (w j + w j) := by abel
              _ = _ := by rw [this, add_zero]
          rw [h'] at h
          exact h
        zero_mem' := by
          change 0 + w ∈ X
          rwa [zero_add]
        neg_mem' := by
          intro v hv
          have : -v = v := by
            funext j
            change -v j = v j
            rw [neg_eq_iff_add_eq_zero, fin_two_add_self]
          change -v + w ∈ X
          rwa [this] }
    refine ⟨L, w, Set.ext fun x => ⟨fun hx => ⟨x + w, ?_, add_add_self x w⟩, ?_⟩⟩
    · change x + w + w ∈ X
      rwa [add_add_self]
    · rintro ⟨v, hv, rfl⟩
      exact hv

/-! ### Minimally infeasible restrictions -/

section MIPE

variable {X : Set (Fin m → Fin 2)}

-- An infeasible partial evaluation has a restriction that is a minimally infeasible partial
-- evaluation.
theorem exists_isMIPE_of_not_isFeasibleEval {K : Finset (Fin m)} {w : K → Fin 2}
    (hw : ¬IsFeasibleEval X K w) :
    ∃ (K' : Finset (Fin m)) (hK' : K' ⊆ K), IsMIPE X K' fun j => w ⟨j, hK' j.2⟩ := by
  classical
  obtain ⟨K', hK', hmin⟩ := WellFounded.has_min (measure Finset.card).wf
    {K' : Finset (Fin m) | ∃ h : K' ⊆ K, ¬IsFeasibleEval X K' fun j => w ⟨j, h j.2⟩}
    ⟨K, subset_rfl, hw⟩
  obtain ⟨hsub, hinf⟩ := hK'
  refine ⟨K', hsub, hinf, fun K'' hK'' => ?_⟩
  by_contra h
  exact hmin K'' ⟨hK''.subset.trans hsub, h⟩ (Finset.card_lt_card hK'')

-- An evaluation outside `X` has a restriction that is a minimally infeasible partial evaluation.
theorem exists_isMIPE_of_notMem {z : Fin m → Fin 2} (hz : z ∉ X) :
    ∃ K : Finset (Fin m), IsMIPE X K fun j => z j := by
  obtain ⟨K, _, hK⟩ := exists_isMIPE_of_not_isFeasibleEval (X := X) (K := Finset.univ)
    (w := fun j => z j) (fun ⟨y, hy, h⟩ => hz (by
      have : y = z := funext fun j => h ⟨j, Finset.mem_univ j⟩
      rwa [← this]))
  exact ⟨K, hK⟩

-- Changing a minimally infeasible partial evaluation in one place gives a feasible one.
theorem IsMIPE.exists_mem_update {K : Finset (Fin m)} {x : K → Fin 2} (hx : IsMIPE X K x)
    (k : K) : ∃ y ∈ X, y k = 1 - x k ∧ ∀ j : K, j ≠ k → y j = x j := by
  classical
  obtain ⟨y, hy, hyx⟩ := hx.2 (K.erase k) (Finset.erase_ssubset k.2)
  refine ⟨y, hy, ?_, fun j hj => hyx ⟨j, Finset.mem_erase.2 ⟨fun h => hj (Subtype.ext h), j.2⟩⟩⟩
  by_contra hne
  apply hx.1
  refine ⟨y, hy, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj
    generalize y j = c at hne ⊢
    generalize x j = c' at hne ⊢
    fin_cases c <;> fin_cases c' <;> simp_all
  · exact hyx ⟨j, Finset.mem_erase.2 ⟨fun h => hj (Subtype.ext h), j.2⟩⟩

end MIPE

/-! ### Possibility domains -/

section Possibility

variable {X : Set (Fin m → Fin 2)}

-- An evaluation of `X` with a prescribed position on an issue, by non-degeneracy.
private noncomputable def witness (hX : IsNonDegenerate X) (j : Fin m) (u : Fin 2) : X :=
  ⟨(hX j u).choose, (hX j u).choose_spec.1⟩

private theorem witness_apply (hX : IsNonDegenerate X) (j : Fin m) (u : Fin 2) :
    (witness hX j u : Fin m → Fin 2) j = u :=
  (hX j u).choose_spec.2

-- If `X` is closed under sums of three elements and has two distinct elements, the sum of the
-- evaluations of three individuals is an IIA, Paretian and non-dictatorial aggregator
-- (Dokow–Holzman, Claim 3.7).
private theorem not_isImpossibilityDomain_of_add_mem
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x + y + z ∈ X) {a b : Fin m → Fin 2} (ha : a ∈ X)
    (hb : b ∈ X) (hab : a ≠ b) : ¬IsImpossibilityDomain X := by
  intro h
  let f : (Fin 3 → X) → X := fun x => ⟨x 0 + x 1 + x 2, hX _ (x 0).2 _ (x 1).2 _ (x 2).2⟩
  have hIIA : IsIIA f := by
    intro j x y hxy
    change (x 0 : Fin m → Fin 2) j + (x 1 : Fin m → Fin 2) j + (x 2 : Fin m → Fin 2) j =
      (y 0 : Fin m → Fin 2) j + (y 1 : Fin m → Fin 2) j + (y 2 : Fin m → Fin 2) j
    rw [hxy 0, hxy 1, hxy 2]
  have hPar : IsParetian f := by
    intro x z hz
    apply Subtype.ext
    change (x 0 : Fin m → Fin 2) + x 1 + x 2 = z
    rw [hz 0, hz 1, hz 2]
    exact add_add_self _ _
  obtain ⟨d, hd⟩ := h (Fin 3) f hIIA hPar
  fin_cases d
  · have h0 := congrArg Subtype.val (hd ![⟨a, ha⟩, ⟨a, ha⟩, ⟨b, hb⟩])
    change a + a + b = a at h0
    rw [self_add_add] at h0
    exact hab h0.symm
  · have h0 := congrArg Subtype.val (hd ![⟨a, ha⟩, ⟨a, ha⟩, ⟨b, hb⟩])
    change a + a + b = a at h0
    rw [self_add_add] at h0
    exact hab h0.symm
  · have h0 := congrArg Subtype.val (hd ![⟨b, hb⟩, ⟨a, ha⟩, ⟨a, ha⟩])
    change b + a + a = a at h0
    rw [add_add_self] at h0
    exact hab h0.symm


-- The aggregator of Claim 3.6 for two individuals, given a set `V` of vertices of `G_X`: on an
-- issue with both positions in `V`, individual `0` decides; with neither, individual `1`; and with
-- exactly one position `u` in `V`, the society adopts `u` unless both individuals reject it.
private noncomputable def splitRule (V : Set (Fin 2 × Fin m)) (j : Fin m) (c₀ c₁ : Fin 2) :
    Fin 2 := by
  classical
  exact if (0, j) ∈ V ∧ (1, j) ∈ V then c₀
    else if (0, j) ∉ V ∧ (1, j) ∉ V then c₁
    else
      let u : Fin 2 := if (0, j) ∈ V then 0 else 1
      if c₀ = u ∨ c₁ = u then u else 1 - u

private theorem splitRule_self (V : Set (Fin 2 × Fin m)) (j : Fin m) (c : Fin 2) :
    splitRule V j c c = c := by
  classical
  unfold splitRule
  by_cases h0 : (0, j) ∈ V <;> by_cases h1 : (1, j) ∈ V <;> fin_cases c <;> simp [h0, h1]

-- If individual `1` does not hold the social position `y`, then `y` lies in `V`.
private theorem mem_of_splitRule_eq_of_ne (V : Set (Fin 2 × Fin m)) (j : Fin m)
    {c₀ c₁ y : Fin 2} (h : splitRule V j c₀ c₁ = y) (hy : c₁ ≠ y) : (y, j) ∈ V := by
  classical
  unfold splitRule at h
  by_cases h0 : (0, j) ∈ V <;> by_cases h1 : (1, j) ∈ V <;>
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases y <;> simp_all

-- If individual `0` does not hold the social position `y`, then the other position lies outside
-- `V`.
private theorem notMem_of_splitRule_eq_of_ne (V : Set (Fin 2 × Fin m)) (j : Fin m)
    {c₀ c₁ y : Fin 2} (h : splitRule V j c₀ c₁ = y) (hy : c₀ ≠ y) : (1 - y, j) ∉ V := by
  classical
  unfold splitRule at h
  by_cases h0 : (0, j) ∈ V <;> by_cases h1 : (1, j) ∈ V <;>
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases y <;> simp_all

-- On an issue with a position outside `V`, individual `0` can be overruled.
private theorem exists_splitRule_ne_left (V : Set (Fin 2 × Fin m)) (j : Fin m)
    (h : ¬((0, j) ∈ V ∧ (1, j) ∈ V)) : ∃ c₀ c₁, splitRule V j c₀ c₁ ≠ c₀ := by
  classical
  unfold splitRule
  by_cases h0 : (0, j) ∈ V <;> by_cases h1 : (1, j) ∈ V
  · exact absurd ⟨h0, h1⟩ h
  · exact ⟨1, 0, by simp [h0, h1]⟩
  · exact ⟨0, 1, by simp [h0, h1]⟩
  · exact ⟨0, 1, by simp [h0, h1]⟩

-- On an issue with a position in `V`, individual `1` can be overruled.
private theorem exists_splitRule_ne_right (V : Set (Fin 2 × Fin m)) (j : Fin m)
    (h : ¬((0, j) ∉ V ∧ (1, j) ∉ V)) : ∃ c₀ c₁, splitRule V j c₀ c₁ ≠ c₁ := by
  classical
  unfold splitRule
  by_cases h0 : (0, j) ∈ V <;> by_cases h1 : (1, j) ∈ V
  · exact ⟨0, 1, by simp [h0, h1]⟩
  · exact ⟨0, 1, by simp [h0, h1]⟩
  · exact ⟨1, 0, by simp [h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ h

-- If some vertex of `G_X` cannot reach another, two individuals have an IIA, Paretian and
-- non-dictatorial aggregator (Dokow–Holzman, Claim 3.6).
private theorem not_isImpossibilityDomain_of_not_reflTransGen (hX : IsNonDegenerate X)
    {a b : Fin 2 × Fin m} (hab : ¬Relation.ReflTransGen (mipeGraph X).Adj a b) :
    ¬IsImpossibilityDomain X := by
  classical
  intro h
  set V : Set (Fin 2 × Fin m) := {c | Relation.ReflTransGen (mipeGraph X).Adj a c} with hV
  have hclosed : ∀ c c', c ∈ V → (mipeGraph X).Adj c c' → c' ∈ V := fun c c' hc h => hc.tail h
  have hmem : ∀ x : Fin 2 → X, (fun j => splitRule V j ((x 0 : Fin m → Fin 2) j)
      ((x 1 : Fin m → Fin 2) j)) ∈ X := by
    intro x
    by_contra hz
    obtain ⟨K, hK⟩ := exists_isMIPE_of_notMem hz
    set z : Fin m → Fin 2 := fun j => splitRule V j ((x 0 : Fin m → Fin 2) j)
      ((x 1 : Fin m → Fin 2) j) with hzdef
    -- Each individual disagrees with `z` somewhere on `K`.
    have hdis : ∀ i : Fin 2, ∃ j : K, (x i : Fin m → Fin 2) j ≠ z j := by
      intro i
      by_contra hall
      push Not at hall
      exact hK.1 ⟨x i, (x i).2, hall⟩
    obtain ⟨ℓ, hℓ⟩ := hdis 0
    have hℓV : (1 - z ℓ, (ℓ : Fin m)) ∉ V := notMem_of_splitRule_eq_of_ne V ℓ rfl hℓ
    by_cases hk : ∃ k : K, (x 1 : Fin m → Fin 2) k ≠ z k ∧ k ≠ ℓ
    · obtain ⟨k, hk, hkℓ⟩ := hk
      have hkV : (z k, (k : Fin m)) ∈ V := mem_of_splitRule_eq_of_ne V k rfl hk
      apply hℓV
      refine hclosed _ _ hkV ⟨fun h' => hkℓ (Subtype.ext h'), K, fun j => z j, k.2, ℓ.2, hK,
        rfl, ?_⟩
      change z ℓ = 1 - (1 - z ℓ)
      generalize z ℓ = c
      fin_cases c <;> rfl
    · push Not at hk
      obtain ⟨k, hk'⟩ := hdis 1
      have hkℓ : k = ℓ := by
        by_contra hne
        exact hne (hk k hk')
      subst hkℓ
      -- Both individuals disagree with `z` at `ℓ`, and then agree with each other there.
      have hsame : (x 0 : Fin m → Fin 2) k = (x 1 : Fin m → Fin 2) k := by
        generalize (x 0 : Fin m → Fin 2) k = c₀ at hℓ ⊢
        generalize (x 1 : Fin m → Fin 2) k = c₁ at hk' ⊢
        generalize z k = y at hℓ hk'
        fin_cases c₀ <;> fin_cases c₁ <;> fin_cases y <;> simp_all
      apply hℓ
      change _ = splitRule V k _ _
      rw [hsame, splitRule_self]
  let f : (Fin 2 → X) → X := fun x => ⟨_, hmem x⟩
  have hIIA : IsIIA f := by
    intro j x y hxy
    change splitRule V j _ _ = splitRule V j _ _
    rw [hxy 0, hxy 1]
  have hPar : IsParetian f := by
    intro x z hz
    apply Subtype.ext
    funext j
    change splitRule V j _ _ = _
    rw [hz 0, hz 1, splitRule_self]
  obtain ⟨d, hd⟩ := h (Fin 2) f hIIA hPar
  have hbV : b ∉ V := hab
  have haV : a ∈ V := Relation.ReflTransGen.refl
  -- A profile in which the individuals take positions `c₀` and `c₁` on issue `j`.
  let prof : Fin m → Fin 2 → Fin 2 → Fin 2 → X := fun j c₀ c₁ i =>
    if i = 0 then witness hX j c₀ else witness hX j c₁
  have hprof : ∀ j c₀ c₁, (f (prof j c₀ c₁) : Fin m → Fin 2) j = splitRule V j c₀ c₁ := by
    intro j c₀ c₁
    change splitRule V j _ _ = _
    simp only [prof, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, witness_apply]
  fin_cases d
  · obtain ⟨b₁, jb⟩ := b
    obtain ⟨c₀, c₁, hne⟩ := exists_splitRule_ne_left V jb (fun h' => by
      fin_cases b₁
      · exact hbV h'.1
      · exact hbV h'.2)
    apply hne
    have := congrArg (fun z : X => (z : Fin m → Fin 2) jb) (hd (prof jb c₀ c₁))
    simp only at this
    rw [hprof] at this
    rw [this]
    simp [prof, witness_apply]
  · obtain ⟨a₁, ja⟩ := a
    obtain ⟨c₀, c₁, hne⟩ := exists_splitRule_ne_right V ja (fun h' => by
      fin_cases a₁
      · exact h'.1 haV
      · exact h'.2 haV)
    apply hne
    have := congrArg (fun z : X => (z : Fin m → Fin 2) ja) (hd (prof ja c₀ c₁))
    simp only at this
    rw [hprof] at this
    rw [this]
    simp [prof, witness_apply]

end Possibility

-- An impossibility domain is totally blocked and is not an affine subspace (Dokow–Holzman, the
-- "only if" direction of Theorem 2.2, by Claims 3.6 and 3.7).
private theorem isTotallyBlocked_and_not_exists_of_isImpossibilityDomain [NeZero m]
    {X : Set (Fin m → Fin 2)} (hX : IsNonDegenerate X) (h : IsImpossibilityDomain X) :
    IsTotallyBlocked X ∧
      ¬∃ (L : AddSubgroup (Fin m → Fin 2)) (w : Fin m → Fin 2), X = (· + w) '' (L : Set _) := by
  refine ⟨⟨hX, fun a b => ?_⟩, fun haff => ?_⟩
  · by_contra hab
    exact not_isImpossibilityDomain_of_not_reflTransGen hX hab h
  · obtain ⟨-, hclosed⟩ := (exists_eq_image_add_iff X).1 haff
    obtain ⟨x, hx, hx0⟩ := hX 0 0
    obtain ⟨y, hy, hy0⟩ := hX 0 1
    refine not_isImpossibilityDomain_of_add_mem hclosed hx hy (fun hxy => ?_) h
    rw [hxy, hy0] at hx0
    exact absurd hx0 (by decide)




/-! ### Positions -/

private theorem fin_two_eq_one_sub_of_ne {a b : Fin 2} (h : a ≠ b) : a = 1 - b := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin_two_one_sub_one_sub (a : Fin 2) : 1 - (1 - a) = a := by
  fin_cases a <;> rfl

private theorem fin_two_one_sub_ne (a : Fin 2) : 1 - a ≠ a := by
  fin_cases a <;> decide

/-! ### Winning coalitions -/

section Winning

variable {X : Set (Fin m → Fin 2)} {N : Type*} [DecidableEq N]

-- Coalition `S` wins position `u` on issue `j`: in every profile in which exactly the members of
-- `S` hold `u` on `j`, the society adopts `u` on `j`.
private def Wins (f : (N → X) → X) (j : Fin m) (u : Fin 2) (S : Finset N) : Prop :=
  ∀ x : N → X, (∀ i, (x i : Fin m → Fin 2) j = if i ∈ S then u else 1 - u) →
    (f x : Fin m → Fin 2) j = u

-- A profile with prescribed positions on one issue.
private noncomputable def colProfile (hX : IsNonDegenerate X) (j : Fin m) (c : N → Fin 2) :
    N → X :=
  fun i => witness hX j (c i)

omit [DecidableEq N] in
private theorem colProfile_apply (hX : IsNonDegenerate X) (j : Fin m) (c : N → Fin 2) (i : N) :
    (colProfile hX j c i : Fin m → Fin 2) j = c i :=
  witness_apply hX j (c i)

omit [DecidableEq N] in
-- Under IIA and Pareto, a position held by every individual on an issue is adopted on it.
private theorem apply_eq_of_forall (hX : IsNonDegenerate X) {f : (N → X) → X} (hIIA : IsIIA f)
    (hPar : IsParetian f) (x : N → X) (j : Fin m) (w : Fin 2)
    (h : ∀ i, (x i : Fin m → Fin 2) j = w) : (f x : Fin m → Fin 2) j = w := by
  have hc : f (fun _ => witness hX j w) = witness hX j w := hPar _ _ fun _ => rfl
  rw [hIIA j x (fun _ => witness hX j w) fun i => by rw [h i, witness_apply]]
  rw [hc, witness_apply]

-- If `S` does not win `u` on `j`, every profile in which exactly `S` holds `u` gives `1 - u`.
private theorem apply_eq_of_not_wins {f : (N → X) → X} (hIIA : IsIIA f) {j : Fin m}
    {u : Fin 2} {S : Finset N} (h : ¬Wins f j u S) (x : N → X)
    (hx : ∀ i, (x i : Fin m → Fin 2) j = if i ∈ S then u else 1 - u) :
    (f x : Fin m → Fin 2) j = 1 - u := by
  simp only [Wins, not_forall] at h
  obtain ⟨y, hy, hne⟩ := h
  rw [hIIA j x y fun i => by rw [hx i, hy i]]
  exact fin_two_eq_one_sub_of_ne hne

-- `S` wins `u` exactly when its complement does not win `1 - u`.
private theorem wins_iff_not_wins_compl [Fintype N] (hX : IsNonDegenerate X)
    {f : (N → X) → X} (hIIA : IsIIA f) (j : Fin m) (u : Fin 2) (S : Finset N) :
    Wins f j u S ↔ ¬Wins f j (1 - u) (Finset.univ \ S) := by
  have hcol : ∀ i, (if i ∈ S then u else 1 - u) =
      if i ∈ Finset.univ \ S then 1 - u else 1 - (1 - u) := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  constructor
  · intro h h'
    let x := colProfile hX j fun i => if i ∈ S then u else 1 - u
    have h1 := h x fun i => colProfile_apply hX j _ i
    have h2 := h' x fun i => by rw [colProfile_apply, hcol]
    rw [h1] at h2
    exact fin_two_one_sub_ne u h2.symm
  · intro h x hx
    have := apply_eq_of_not_wins hIIA h x fun i => by rw [hx i, hcol]
    rwa [fin_two_one_sub_one_sub] at this

-- Dokow–Holzman, Claim 3.1: an arc `u_k → v_ℓ` of `G_X` makes every coalition winning `u` on `k`
-- win `v` on `ℓ`.
private theorem wins_of_adj (hX : IsNonDegenerate X) {f : (N → X) → X} (hIIA : IsIIA f)
    (hPar : IsParetian f) {u v : Fin 2} {k ℓ : Fin m} (h : (mipeGraph X).Adj (u, k) (v, ℓ))
    {S : Finset N} (hS : Wins f k u S) : Wins f ℓ v S := by
  obtain ⟨hkl, K, x, hk, hl, hx, hxk, hxl⟩ := h
  change k ≠ ℓ at hkl
  change x ⟨k, hk⟩ = u at hxk
  change x ⟨ℓ, hl⟩ = 1 - v at hxl
  have hkl' : (⟨k, hk⟩ : K) ≠ ⟨ℓ, hl⟩ := fun h => hkl (congrArg Subtype.val h)
  intro y hy
  by_contra hne
  obtain ⟨a, ha, hal, hax⟩ := hx.exists_mem_update ⟨ℓ, hl⟩
  obtain ⟨b, hb, hbk, hbx⟩ := hx.exists_mem_update ⟨k, hk⟩
  let z : N → X := fun i => if i ∈ S then ⟨a, ha⟩ else ⟨b, hb⟩
  have hzk : (f z : Fin m → Fin 2) k = u := hS z fun i => by
    by_cases hi : i ∈ S
    · simp only [z, hi, ↓reduceIte]
      rw [← hxk]
      exact hax ⟨k, hk⟩ hkl'
    · simp only [z, hi, ↓reduceIte]
      rw [← hxk]
      exact hbk
  have hzl : (f z : Fin m → Fin 2) ℓ = 1 - v := by
    rw [hIIA ℓ z y fun i => by
      rw [hy i]
      by_cases hi : i ∈ S
      · simp only [z, hi, ↓reduceIte]
        rw [show a ℓ = 1 - x ⟨ℓ, hl⟩ from hal, hxl, fin_two_one_sub_one_sub]
      · simp only [z, hi, ↓reduceIte]
        change b ℓ = 1 - v
        rw [← hxl]
        exact hbx ⟨ℓ, hl⟩ hkl'.symm]
    exact fin_two_eq_one_sub_of_ne hne
  apply hx.1
  refine ⟨f z, (f z).2, fun j => ?_⟩
  by_cases hjk : j = ⟨k, hk⟩
  · subst hjk
    rw [hxk]
    exact hzk
  · by_cases hjl : j = ⟨ℓ, hl⟩
    · subst hjl
      rw [hxl]
      exact hzl
    · refine apply_eq_of_forall hX hIIA hPar z j (x j) fun i => ?_
      by_cases hi : i ∈ S
      · simp only [z, hi, ↓reduceIte]
        exact hax j hjl
      · simp only [z, hi, ↓reduceIte]
        exact hbx j hjk

-- Paths of `G_X` carry winning coalitions along.
private theorem wins_of_reflTransGen (hX : IsNonDegenerate X) {f : (N → X) → X}
    (hIIA : IsIIA f) (hPar : IsParetian f) {a b : Fin 2 × Fin m}
    (h : Relation.ReflTransGen (mipeGraph X).Adj a b) {S : Finset N} (hS : Wins f a.2 a.1 S) :
    Wins f b.2 b.1 S := by
  induction h with
  | refl => exact hS
  | tail _ hbc ih => exact wins_of_adj hX hIIA hPar hbc ih

-- Dokow–Holzman, Claim 3.3: with a minimally infeasible partial evaluation on three issues and a
-- neutral aggregator, a winning coalition split in two has a winning part.
private theorem wins_or_wins_of_wins_union (hX : IsNonDegenerate X) {f : (N → X) → X}
    (hIIA : IsIIA f) (hPar : IsParetian f)
    (hneu : ∀ (j j' : Fin m) (u u' : Fin 2) (S : Finset N), Wins f j u S → Wins f j' u' S)
    {K : Finset (Fin m)} {x : K → Fin 2} (hx : IsMIPE X K x) {p q r : K} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {S T : Finset N} (hST : Disjoint S T)
    (hU : Wins f p 0 (S ∪ T)) : Wins f p 0 S ∨ Wins f p 0 T := by
  by_contra hno
  push Not at hno
  obtain ⟨hS, hT⟩ := hno
  obtain ⟨bq, hbq, hbqq, hbqx⟩ := hx.exists_mem_update q
  obtain ⟨br, hbr, hbrr, hbrx⟩ := hx.exists_mem_update r
  obtain ⟨bp, hbp, hbpp, hbpx⟩ := hx.exists_mem_update p
  let z : N → X := fun i =>
    if i ∈ S then ⟨bq, hbq⟩ else if i ∈ T then ⟨br, hbr⟩ else ⟨bp, hbp⟩
  have hnT : ∀ i ∈ S, i ∉ T := fun i hi hiT => Finset.disjoint_left.1 hST hi hiT
  have h1 : (f z : Fin m → Fin 2) p = x p := hneu p p 0 (x p) _ hU z fun i => by
    by_cases hi : i ∈ S
    · simp only [z, hi, ↓reduceIte, Finset.mem_union, true_or]
      exact hbqx p hpq
    · by_cases hiT : i ∈ T
      · simp only [z, hi, hiT, ↓reduceIte, Finset.mem_union, or_true]
        exact hbrx p hpr
      · simp only [z, hi, hiT, ↓reduceIte, Finset.mem_union, or_self]
        exact hbpp
  have h2 : (f z : Fin m → Fin 2) q = x q := by
    have hS' : ¬Wins f q (1 - x q) S := fun h => hS (hneu q p (1 - x q) 0 S h)
    have := apply_eq_of_not_wins hIIA hS' z fun i => by
      rw [fin_two_one_sub_one_sub]
      by_cases hi : i ∈ S
      · simp only [z, hi, ↓reduceIte]
        exact hbqq
      · by_cases hiT : i ∈ T
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hbrx q hqr
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hbpx q hpq.symm
    rwa [fin_two_one_sub_one_sub] at this
  have h3 : (f z : Fin m → Fin 2) r = x r := by
    have hT' : ¬Wins f r (1 - x r) T := fun h => hT (hneu r p (1 - x r) 0 T h)
    have := apply_eq_of_not_wins hIIA hT' z fun i => by
      rw [fin_two_one_sub_one_sub]
      by_cases hi : i ∈ S
      · simp only [z, hi, hnT i hi, ↓reduceIte]
        exact hbqx r hqr.symm
      · by_cases hiT : i ∈ T
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hbrr
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hbpx r hpr.symm
    rwa [fin_two_one_sub_one_sub] at this
  apply hx.1
  refine ⟨f z, (f z).2, fun j => ?_⟩
  by_cases hjp : j = p
  · subst hjp
    exact h1
  by_cases hjq : j = q
  · subst hjq
    exact h2
  by_cases hjr : j = r
  · subst hjr
    exact h3
  refine apply_eq_of_forall hX hIIA hPar z j (x j) fun i => ?_
  by_cases hi : i ∈ S
  · simp only [z, hi, ↓reduceIte]
    exact hbqx j hjq
  · by_cases hiT : i ∈ T
    · simp only [z, hi, hiT, ↓reduceIte]
      exact hbrx j hjr
    · simp only [z, hi, hiT, ↓reduceIte]
      exact hbpx j hjp

-- Dokow–Holzman, Claim 3.4: a minimally infeasible partial evaluation with a feasible one at
-- distance two makes a neutral aggregator's winning coalitions monotone.
private theorem wins_of_subset (hX : IsNonDegenerate X) {f : (N → X) → X} (hIIA : IsIIA f)
    (hPar : IsParetian f)
    (hneu : ∀ (j j' : Fin m) (u u' : Fin 2) (S : Finset N), Wins f j u S → Wins f j' u' S)
    {K : Finset (Fin m)} {x : K → Fin 2} (hx : IsMIPE X K x) {p q : K} (hpq : p ≠ q)
    {y : Fin m → Fin 2} (hy : y ∈ X) (hyp : y p = 1 - x p) (hyq : y q = 1 - x q)
    (hyx : ∀ j : K, j ≠ p → j ≠ q → y j = x j) {S T : Finset N} (hST : S ⊆ T)
    (hS : Wins f p 0 S) : Wins f p 0 T := by
  by_contra hT
  obtain ⟨bq, hbq, hbqq, hbqx⟩ := hx.exists_mem_update q
  obtain ⟨bp, hbp, hbpp, hbpx⟩ := hx.exists_mem_update p
  let z : N → X := fun i =>
    if i ∈ S then ⟨bq, hbq⟩ else if i ∈ T then ⟨y, hy⟩ else ⟨bp, hbp⟩
  have h1 : (f z : Fin m → Fin 2) p = x p := hneu p p 0 (x p) _ hS z fun i => by
    by_cases hi : i ∈ S
    · simp only [z, hi, ↓reduceIte]
      exact hbqx p hpq
    · by_cases hiT : i ∈ T
      · simp only [z, hi, hiT, ↓reduceIte]
        exact hyp
      · simp only [z, hi, hiT, ↓reduceIte]
        exact hbpp
  have h2 : (f z : Fin m → Fin 2) q = x q := by
    have hT' : ¬Wins f q (1 - x q) T := fun h => hT (hneu q p (1 - x q) 0 T h)
    have := apply_eq_of_not_wins hIIA hT' z fun i => by
      rw [fin_two_one_sub_one_sub]
      by_cases hi : i ∈ S
      · simp only [z, hi, hST hi, ↓reduceIte]
        exact hbqq
      · by_cases hiT : i ∈ T
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hyq
        · simp only [z, hi, hiT, ↓reduceIte]
          exact hbpx q hpq.symm
    rwa [fin_two_one_sub_one_sub] at this
  apply hx.1
  refine ⟨f z, (f z).2, fun j => ?_⟩
  by_cases hjp : j = p
  · subst hjp
    exact h1
  by_cases hjq : j = q
  · subst hjq
    exact h2
  refine apply_eq_of_forall hX hIIA hPar z j (x j) fun i => ?_
  by_cases hi : i ∈ S
  · simp only [z, hi, ↓reduceIte]
    exact hbqx j hjq
  · by_cases hiT : i ∈ T
    · simp only [z, hi, hiT, ↓reduceIte]
      exact hyx j hjp hjq
    · simp only [z, hi, hiT, ↓reduceIte]
      exact hbpx j hjp

end Winning


/-! ### Minimally infeasible partial evaluations of a totally blocked set -/

section Blocked

variable {X : Set (Fin m → Fin 2)}

-- Dokow–Holzman, Claim 3.2: a totally blocked set has a minimally infeasible partial evaluation on
-- at least three issues.
private theorem exists_isMIPE_three_le_card [NeZero m] (hX : IsNonDegenerate X)
    (hreach : ∀ a b, Relation.ReflTransGen (mipeGraph X).Adj a b) :
    ∃ (K : Finset (Fin m)) (x : K → Fin 2), IsMIPE X K x ∧ 3 ≤ K.card := by
  classical
  by_contra hno
  push Not at hno
  -- Every arc comes from a minimally infeasible partial evaluation on two issues, and forces
  -- positions.
  have harc : ∀ a b, (mipeGraph X).Adj a b → ∀ y ∈ X, y a.2 = a.1 → y b.2 = b.1 := by
    rintro ⟨u, k⟩ ⟨v, ℓ⟩ ⟨hkl, K, x, hk, hl, hx, hxk, hxl⟩ y hy hyk
    change k ≠ ℓ at hkl
    change y k = u at hyk
    change y ℓ = v
    have hcard : K.card ≤ 2 := Nat.lt_succ_iff.1 (hno K x hx)
    have hK : ∀ j ∈ K, j = k ∨ j = ℓ := by
      intro j hj
      by_contra hne
      push Not at hne
      have : ({k, ℓ, j} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hkl, hne.1.symm]),
          Finset.card_pair (Ne.symm hne.2)]
      have hsub : ({k, ℓ, j} : Finset (Fin m)) ⊆ K := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hk
        · exact hl
        · exact hj
      have := Finset.card_le_card hsub
      omega
    by_contra hyl
    apply hx.1
    refine ⟨y, hy, fun j => ?_⟩
    rcases hK j j.2 with h | h
    · have : j = ⟨k, hk⟩ := Subtype.ext h
      subst this
      rw [hyk]
      exact hxk.symm
    · have : j = ⟨ℓ, hl⟩ := Subtype.ext h
      subst this
      change y ℓ = x ⟨ℓ, hl⟩
      rw [show x ⟨ℓ, hl⟩ = 1 - v from hxl]
      exact fin_two_eq_one_sub_of_ne hyl
  have hpath : ∀ a b, Relation.ReflTransGen (mipeGraph X).Adj a b →
      ∀ y ∈ X, y a.2 = a.1 → y b.2 = b.1 := by
    intro a b hab
    induction hab with
    | refl => exact fun y _ h => h
    | tail _ hbc ih => exact fun y hy h => harc _ _ hbc y hy (ih y hy h)
  obtain ⟨y, hy, hy0⟩ := hX 0 0
  have h1 : y 0 = 1 := hpath (0, 0) (1, 0) (hreach _ _) y hy hy0
  rw [hy0] at h1
  exact absurd h1 (by decide)

-- A `K`-evaluation changed on a set `D` of issues of `K`.
private def flipOn {K : Finset (Fin m)} (x : K → Fin 2) (D : Finset K) : K → Fin 2 :=
  fun j => if j ∈ D then 1 - x j else x j

-- Dokow–Holzman, Claim 3.5, first step: if no minimally infeasible partial evaluation has a
-- feasible one at distance two, the evaluations at distance two from one are again minimally
-- infeasible.
private theorem isMIPE_flipOn_pair
    (hno : ∀ (K : Finset (Fin m)) (x : K → Fin 2), IsMIPE X K x → ∀ p q : K, p ≠ q →
      ¬IsFeasibleEval X K (flipOn x {p, q}))
    {K : Finset (Fin m)} {x : K → Fin 2} (hx : IsMIPE X K x) {p q : K} (hpq : p ≠ q) :
    IsMIPE X K (flipOn x {p, q}) := by
  classical
  -- A restriction of `flipOn x {p, q}` that misses `p` or `q` is feasible.
  have hmiss : ∀ (K' : Finset (Fin m)) (hK' : K' ⊆ K), ((p : Fin m) ∉ K' ∨ (q : Fin m) ∉ K') →
      IsFeasibleEval X K' fun j => flipOn x {p, q} ⟨j, hK' j.2⟩ := by
    intro K' hK' hpq'
    rcases hpq' with hp | hq
    · obtain ⟨y, hy, hyq, hyx⟩ := hx.exists_mem_update q
      refine ⟨y, hy, fun j => ?_⟩
      have hjp : (⟨j, hK' j.2⟩ : K) ≠ p := fun h => hp (h ▸ j.2)
      by_cases hjq : (⟨j, hK' j.2⟩ : K) = q
      · have hjq' : (j : Fin m) = q := by simpa using congrArg Subtype.val hjq
        simp only [flipOn, Finset.mem_insert, Finset.mem_singleton, hjq, or_true, ↓reduceIte]
        rw [hjq', hyq]
      · simp only [flipOn, Finset.mem_insert, Finset.mem_singleton, hjp, hjq, or_self,
          ↓reduceIte]
        exact hyx _ hjq
    · obtain ⟨y, hy, hyp, hyx⟩ := hx.exists_mem_update p
      refine ⟨y, hy, fun j => ?_⟩
      have hjq : (⟨j, hK' j.2⟩ : K) ≠ q := fun h => hq (h ▸ j.2)
      by_cases hjp : (⟨j, hK' j.2⟩ : K) = p
      · have hjp' : (j : Fin m) = p := by simpa using congrArg Subtype.val hjp
        simp only [flipOn, Finset.mem_insert, Finset.mem_singleton, hjp, true_or, ↓reduceIte]
        rw [hjp', hyp]
      · simp only [flipOn, Finset.mem_insert, Finset.mem_singleton, hjp, hjq, or_self,
          ↓reduceIte]
        exact hyx _ hjp
  refine ⟨hno K x hx p q hpq, fun K' hK' => ?_⟩
  by_contra hinf
  by_cases hmem : (p : Fin m) ∈ K' ∧ (q : Fin m) ∈ K'
  · obtain ⟨K'', hK'', hmipe⟩ := exists_isMIPE_of_not_isFeasibleEval hinf
    by_cases hmem' : (p : Fin m) ∈ K'' ∧ (q : Fin m) ∈ K''
    · -- Changing the restriction back at `p` and `q` gives the restriction of `x`, which is
      -- feasible, contradicting the hypothesis.
      have hsub : K'' ⊂ K := lt_of_le_of_lt hK'' hK'
      apply hno K'' _ hmipe ⟨p, hmem'.1⟩ ⟨q, hmem'.2⟩ (fun h => hpq (Subtype.ext
        (by simpa using congrArg Subtype.val h)))
      obtain ⟨y, hy, hyx⟩ := hx.2 K'' hsub
      refine ⟨y, hy, fun j => ?_⟩
      rw [hyx j]
      simp only [flipOn, Finset.mem_insert, Finset.mem_singleton]
      by_cases hjp : (⟨j, hK''.trans hK'.subset j.2⟩ : K) = p
      · have : j = ⟨p, hmem'.1⟩ := Subtype.ext (by simpa using congrArg Subtype.val hjp)
        subst this
        simp only [hjp, true_or, ↓reduceIte, fin_two_one_sub_one_sub]
      · by_cases hjq : (⟨j, hK''.trans hK'.subset j.2⟩ : K) = q
        · have : j = ⟨q, hmem'.2⟩ := Subtype.ext (by simpa using congrArg Subtype.val hjq)
          subst this
          simp only [hjq, or_true, ↓reduceIte, fin_two_one_sub_one_sub]
        · have hjp' : j ≠ ⟨p, hmem'.1⟩ := fun h =>
            hjp (Subtype.ext (by simpa using congrArg Subtype.val h))
          have hjq' : j ≠ ⟨q, hmem'.2⟩ := fun h =>
            hjq (Subtype.ext (by simpa using congrArg Subtype.val h))
          simp only [hjp, hjq, hjp', hjq', or_self, ↓reduceIte]
    · exact hmipe.1 (hmiss K'' (hK''.trans hK'.subset) (by tauto))
  · exact hinf (hmiss K' hK'.subset (by tauto))

-- Dokow–Holzman, Claim 3.5, second step: under the same hypothesis, the evaluations at an even
-- distance from a minimally infeasible partial evaluation are again minimally infeasible.
private theorem isMIPE_flipOn_of_even
    (hno : ∀ (K : Finset (Fin m)) (x : K → Fin 2), IsMIPE X K x → ∀ p q : K, p ≠ q →
      ¬IsFeasibleEval X K (flipOn x {p, q}))
    {K : Finset (Fin m)} {x : K → Fin 2} (hx : IsMIPE X K x) :
    ∀ (n : ℕ) (D : Finset K), D.card = 2 * n → IsMIPE X K (flipOn x D) := by
  classical
  intro n
  induction n with
  | zero =>
    intro D hD
    have hD0 : D = ∅ := Finset.card_eq_zero.1 (by simpa using hD)
    have : flipOn x ∅ = x := funext fun j => by simp [flipOn]
    rwa [hD0, this]
  | succ n ih =>
    intro D hD
    obtain ⟨p, hp⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < D.card) p
    set D' := (D.erase p).erase q with hD'
    have hD'card : D'.card = 2 * n := by
      rw [hD', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hqp, hq⟩),
        Finset.card_erase_of_mem hp]
      omega
    have h' := isMIPE_flipOn_pair hno (ih D' hD'card) (Ne.symm hqp)
    have : flipOn (flipOn x D') {p, q} = flipOn x D := funext fun j => by
      simp only [flipOn, Finset.mem_insert, Finset.mem_singleton, hD', Finset.mem_erase]
      by_cases hjp : j = p
      · subst hjp
        simp [hp, Ne.symm hqp]
      · by_cases hjq : j = q
        · subst hjq
          simp [hq, hqp]
        · simp [hjp, hjq]
    rwa [this] at h'

-- Dokow–Holzman, Claim 3.5, whose conclusion is that `X` is an affine subspace: if no minimally
-- infeasible partial evaluation has a feasible one at distance two, `X` is closed under sums of
-- three elements, by a parity argument derived here in place of the source's linear equations.
private theorem add_mem_of_forall_not_isFeasibleEval
    (hno : ∀ (K : Finset (Fin m)) (x : K → Fin 2), IsMIPE X K x → ∀ p q : K, p ≠ q →
      ¬IsFeasibleEval X K (flipOn x {p, q})) :
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + b + c ∈ X := by
  classical
  intro a ha b hb c hc
  by_contra hs
  obtain ⟨K, hK⟩ := exists_isMIPE_of_notMem hs
  set s : K → Fin 2 := fun j => (a + b + c) j with hsdef
  -- The issues of `K` where an evaluation differs from `s`.
  let D : (Fin m → Fin 2) → Finset K := fun e => Finset.univ.filter fun j => e j ≠ s j
  have hflip : ∀ e : Fin m → Fin 2, flipOn s (D e) = fun j : K => e j := fun e =>
      funext fun j => by
    by_cases h : e j = s j
    · simp [flipOn, D, h]
    · have : j ∈ D e := by simp [D, h]
      simp only [flipOn, this, ↓reduceIte]
      exact (fin_two_eq_one_sub_of_ne h).symm
  -- Each of `a`, `b`, `c` differs from `s` on an odd number of issues of `K`.
  have hodd : ∀ e ∈ X, (D e).card % 2 = 1 := by
    intro e he
    by_contra heven
    have h2 : (D e).card = 2 * ((D e).card / 2) := by omega
    have := isMIPE_flipOn_of_even hno hK _ (D e) h2
    rw [hflip] at this
    exact this.1 ⟨e, he, fun j => rfl⟩
  -- The three counts add up to an even number.
  have hsum : (D a).card + (D b).card + (D c).card =
      2 * (Finset.univ.filter fun j : K => ¬(a j = b j ∧ b j = c j)).card := by
    simp only [D, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hsdef, Pi.add_apply]
    generalize a j = x₁
    generalize b j = x₂
    generalize c j = x₃
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> decide
  have h1 := hodd a ha
  have h2 := hodd b hb
  have h3 := hodd c hc
  omega

end Blocked

/-! ### The characterization -/

section Characterization

variable {X : Set (Fin m → Fin 2)}

-- A totally blocked set that is not an affine subspace is an impossibility domain (Dokow–Holzman,
-- the "if" direction of Theorem 2.2, by Claims 3.1–3.5).
private theorem isImpossibilityDomain_of_isTotallyBlocked [NeZero m] (hX : IsNonDegenerate X)
    (htb : IsTotallyBlocked X)
    (hna : ¬∃ (L : AddSubgroup (Fin m → Fin 2)) (w : Fin m → Fin 2), X = (· + w) '' (L : Set _)) :
    IsImpossibilityDomain X := by
  classical
  intro N _ _ f hIIA hPar
  have hneu : ∀ (j j' : Fin m) (u u' : Fin 2) (S : Finset N), Wins f j u S → Wins f j' u' S :=
    fun j j' u u' S h => wins_of_reflTransGen (a := (u, j)) (b := (u', j')) hX hIIA hPar
      (htb.2 _ _) h
  -- One collection of winning coalitions.
  let W : Finset N → Prop := fun S => Wins f 0 0 S
  have hW : ∀ j u S, Wins f j u S ↔ W S := fun j u S => ⟨hneu j 0 u 0 S, hneu 0 j 0 u S⟩
  have hdual : ∀ S, W S ↔ ¬W (Finset.univ \ S) := fun S => by
    rw [show W S ↔ Wins f 0 0 S from Iff.rfl, wins_iff_not_wins_compl hX hIIA, hW]
  have hWuniv : W Finset.univ := fun x hx => apply_eq_of_forall hX hIIA hPar x 0 0 fun i => by
    simpa using hx i
  have hWempty : ¬W ∅ := by
    rw [hdual, Finset.sdiff_empty, not_not]
    exact hWuniv
  -- Decomposability (Claim 3.3), from a minimally infeasible partial evaluation on three issues
  -- (Claim 3.2).
  obtain ⟨K, x, hx, hK⟩ := exists_isMIPE_three_le_card hX htb.2
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ : ∃ p q r : K, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    have : 3 ≤ Fintype.card K := by simpa using hK
    obtain ⟨p⟩ : Nonempty K := ⟨⟨_, (Finset.card_pos.1 (by omega)).choose_spec⟩⟩
    obtain ⟨q, hqp⟩ := Fintype.exists_ne_of_one_lt_card (by omega) p
    obtain ⟨r, hr⟩ : ∃ r : K, r ≠ p ∧ r ≠ q := by
      by_contra hno
      push Not at hno
      have : Finset.univ ⊆ ({p, q} : Finset K) := fun r _ => by
        by_cases hrp : r = p
        · simp [hrp]
        · simp [hno r hrp]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := p) (b := q)
      omega
    exact ⟨p, q, r, hqp.symm, hr.1.symm, hr.2.symm⟩
  have hdec : ∀ S T : Finset N, Disjoint S T → W (S ∪ T) → W S ∨ W T := by
    intro S T hST hU
    rcases wins_or_wins_of_wins_union hX hIIA hPar hneu hx hpq hpr hqr hST
      ((hW _ _ _).2 hU) with h | h
    · exact Or.inl ((hW _ _ _).1 h)
    · exact Or.inr ((hW _ _ _).1 h)
  -- A winning singleton.
  obtain ⟨d, hd⟩ : ∃ d, W {d} := by
    obtain ⟨S, hS, hmin⟩ := WellFounded.has_min (measure Finset.card).wf {S | W S}
      ⟨Finset.univ, hWuniv⟩
    have hS0 : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hWempty (h ▸ hS)
    obtain ⟨i, hi⟩ := hS0
    refine ⟨i, ?_⟩
    have hsplit : S = {i} ∪ S.erase i := (Finset.insert_erase hi).symm
    rcases hdec {i} (S.erase i) (Finset.disjoint_singleton_left.2 (Finset.notMem_erase i S))
      (hsplit ▸ hS) with h | h
    · exact h
    · exact absurd (Finset.card_erase_lt_of_mem hi) (hmin _ h)
  -- Monotonicity (Claims 3.4 and 3.5).
  have hmono : ∀ S T : Finset N, S ⊆ T → W S → W T := by
    by_cases hno : ∀ (K : Finset (Fin m)) (x : K → Fin 2), IsMIPE X K x → ∀ p q : K, p ≠ q →
        ¬IsFeasibleEval X K (flipOn x {p, q})
    · exact absurd ((exists_eq_image_add_iff X).2 ⟨(hX 0 0).imp fun _ h => h.1,
        add_mem_of_forall_not_isFeasibleEval hno⟩) hna
    · push Not at hno
      obtain ⟨K', x', hx', p', q', hpq', y, hy, hyx⟩ := hno
      intro S T hST hS
      refine (hW p' 0 T).1 (wins_of_subset hX hIIA hPar hneu hx' hpq' hy ?_ ?_ ?_ hST
        ((hW p' 0 S).2 hS))
      · simpa [flipOn] using hyx p'
      · simpa [flipOn] using hyx q'
      · intro j hjp hjq
        simpa [flipOn, hjp, hjq] using hyx j
  -- The winning coalitions are those containing `d`.
  have hWd : ∀ S, W S ↔ d ∈ S := fun S => by
    constructor
    · intro hS
      by_contra hdS
      exact (hdual S).1 hS (hmono {d} _ (Finset.singleton_subset_iff.2 (by simpa using hdS)) hd)
    · intro hdS
      exact hmono {d} S (Finset.singleton_subset_iff.2 hdS) hd
  refine ⟨d, fun y => Subtype.ext (funext fun j => ?_)⟩
  set S := Finset.univ.filter fun i => (y i : Fin m → Fin 2) j = 1 with hSdef
  have hcol : ∀ i, (y i : Fin m → Fin 2) j = if i ∈ S then 1 else 1 - 1 := fun i => by
    by_cases hi : (y i : Fin m → Fin 2) j = 1
    · simp [hSdef, hi]
    · simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte]
      exact fin_two_eq_one_sub_of_ne hi
  by_cases hdy : (y d : Fin m → Fin 2) j = 1
  · rw [hdy]
    exact (hW j 1 S).2 ((hWd S).2 (by simp [hSdef, hdy])) y hcol
  · have hnot : ¬Wins f j 1 S := fun h => ((hWd S).1 ((hW j 1 S).1 h)) |> fun hd' => by
      simp [hSdef, hdy] at hd'
    rw [apply_eq_of_not_wins hIIA hnot y hcol]
    exact (fin_two_eq_one_sub_of_ne hdy).symm

/-- **Characterization of impossibility domains.** Let $m \ge 1$ and let $X \subseteq \{0, 1\}^m$
be a non-degenerate set of feasible evaluations of $m$ issues: for every issue $j$ and every
position $u \in \{0, 1\}$, some $x \in X$ has $x_j = u$. For a finite nonempty society $N$, an
aggregator is a map $f : X^N \to X$. It is independent of irrelevant alternatives if
$f(x)_j = f(y)_j$ for every issue $j$ and all profiles $x, y \in X^N$ with $x^i_j = y^i_j$ for
every $i \in N$; Paretian if $f(x) = z$ whenever $x^i = z$ for every $i \in N$; and dictatorial if
some $d \in N$ has $f(x) = x^d$ for every profile $x$. The set $X$ is an impossibility domain if
for every finite nonempty society $N$, every aggregator $f : X^N \to X$ that is independent of
irrelevant alternatives and Paretian is dictatorial.

A minimally infeasible partial evaluation is an assignment $x \in \{0, 1\}^K$ of positions to a
set $K$ of issues that no member of $X$ extends, while some member of $X$ extends its restriction to
every proper subset of $K$. The set $X$ is totally blocked if the directed graph $G_X$ on the $2m$
vertices $u_j$, for the positions $u \in \{0, 1\}$ and the issues $j$, with an arc
$u_k \to v_\ell$ when $k \ne \ell$ and some minimally infeasible partial evaluation $x$ has
$x_k = u$ and $x_\ell = 1 - v$, is strongly connected. An affine subspace of $\{0, 1\}^m$ is a set
$L + w = \{x + w : x \in L\}$ for a linear subspace $L$, a nonempty subset closed under
coordinatewise addition modulo $2$, and a vector $w$.

Then $X$ is an impossibility domain if and only if $X$ is totally blocked and is not an affine
subspace of $\{0, 1\}^m$.

Source: E. Dokow and R. Holzman, "Aggregation of binary evaluations", Journal of Economic Theory
145(2) (2010), 495–511 (the published version), Theorem 2.2 (p. 501), with the definitions of
Section 2 (pp. 498–500). -/
theorem isImpossibilityDomain_iff [NeZero m] (hX : IsNonDegenerate X) :
    IsImpossibilityDomain X ↔ IsTotallyBlocked X ∧
      ¬∃ (L : AddSubgroup (Fin m → Fin 2)) (w : Fin m → Fin 2), X = (· + w) '' (L : Set _) :=
  ⟨isTotallyBlocked_and_not_exists_of_isImpossibilityDomain hX,
    fun h => isImpossibilityDomain_of_isTotallyBlocked hX h.1 h.2⟩

end Characterization


end MathlibExt.GameTheory.SocialChoice.BinaryAggregation
