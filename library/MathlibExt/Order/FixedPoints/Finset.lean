/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite iteration to least and greatest fixed points on `Finset`s
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints
import Mathlib.Order.Iterate

/-!
# Finite iteration to least and greatest fixed points on `Finset`s

For a monotone functional `f : Finset α → Finset α` on a finite type,
`Finset.lfpFin f` and `Finset.gfpFin f` compute the least and
greatest fixed points of `f` by iterating `f` from `∅` respectively
`Finset.univ` for `Fintype.card α` steps; the iteration has
stabilized by then, by a cardinality argument on the strictly
monotone chain (`Finset.lfpFin_fixed`, `Finset.gfpFin_fixed`), and
Park-style lemmas (`Finset.lfpFin_le`, `Finset.le_gfpFin`) identify
the results as the least and greatest fixed points.  Bridge lemmas
(`Finset.mem_finset_iterate_iff`, `Finset.mem_lfpFin_iff_lfp` and
their duals) identify the finite iterates with the iterates of a
predicate functional and hence with its Knaster-Tarski fixed points
`OrderHom.lfp` and `OrderHom.gfp` from `Mathlib.Order.FixedPoints`;
upstream Mathlib has those `OrderHom` fixed points but no
`Fintype.card`-bounded iterate API on `Finset`s, hence this module.
-/

@[expose] public section

namespace Finset

section FiniteIteration

variable {α : Type*} [Fintype α]

/-- **Least fixed point of a finset map by finite iteration.** Let $\alpha$ be a finite type with
$|\alpha|$ elements, let $f$ map subsets of $\alpha$ to subsets of $\alpha$, and write $f^n$ for the
$n$-fold iterate of $f$. Then $\mathrm{lfp}_{\mathrm{fin}}(f)$ is the set $f^{|\alpha|}(\emptyset)$,
obtained by applying $f$ to the empty set $|\alpha|$ times.

For monotone $f$ the iteration has stabilized after $|\alpha|$ steps, and the result is the least
fixed point of $f$. -/
def lfpFin (f : Finset α → Finset α) : Finset α :=
  f^[Fintype.card α] ∅

/-- **Greatest fixed point of a finset map by finite iteration.** Let $\alpha$ be a finite type
with $|\alpha|$ elements, let $f$ map subsets of $\alpha$ to subsets of $\alpha$, and write $f^n$
for the $n$-fold iterate of $f$. Then $\mathrm{gfp}_{\mathrm{fin}}(f)$ is the set
$f^{|\alpha|}(\alpha)$, obtained by applying $f$ to the whole of $\alpha$ $|\alpha|$ times.

For monotone $f$ the iteration has stabilized after $|\alpha|$ steps, and the result is the
greatest fixed point of $f$. -/
def gfpFin (f : Finset α → Finset α) : Finset α :=
  f^[Fintype.card α] Finset.univ

/-- **An iteration that raises a bounded measure at every move stabilizes.** Let $f : \beta \to
\beta$, $a \in \beta$, $N \in \mathbb{N}$ and $\mu : \beta \to \mathbb{N}$ with $\mu(b) \le N$ for
every $b$, and suppose that for every $n$ with $f^{n+1}(a) \ne f^n(a)$ we have
$\mu(f^n(a)) < \mu(f^{n+1}(a))$. Then $f^N(a)$ is a fixed point of $f$.

The measures $\mu(f^n(a))$ form a bounded monotone sequence that stays constant once it pauses,
so by `Nat.stabilises_of_monotone` it is constant from step $N$ on, and hence
$f^{N+1}(a) = f^N(a)$. -/
private theorem iterate_fixed_of_measure {β : Type*} {f : β → β} {a : β} (μ : β → ℕ) (N : ℕ)
    (hμ : ∀ b, μ b ≤ N)
    (hstep : ∀ n, f^[n + 1] a ≠ f^[n] a → μ (f^[n] a) < μ (f^[n + 1] a)) :
    f (f^[N] a) = f^[N] a := by
  -- a step that does not change the measure does not move the iterate
  have hstay : ∀ n, μ (f^[n] a) = μ (f^[n + 1] a) → f^[n + 1] a = f^[n] a := fun n heq =>
    by_contra fun hne => (hstep n hne).ne heq
  have hmono : Monotone fun n => μ (f^[n] a) := monotone_nat_of_le_succ fun n => by
    by_cases h : f^[n + 1] a = f^[n] a
    · rw [h]
    · exact (hstep n h).le
  have hpersist : ∀ m, μ (f^[m] a) = μ (f^[m + 1] a) →
      μ (f^[m + 1] a) = μ (f^[m + 2] a) := fun m heq => by
    have hfix := hstay m heq
    rw [Function.iterate_succ_apply' f (m + 1), hfix, ← Function.iterate_succ_apply' f m]
    exact heq
  have hN : μ (f^[N + 1] a) = μ (f^[N] a) :=
    Nat.stabilises_of_monotone (f := fun n => μ (f^[n] a)) (n := N + 1) hmono
      (fun m => hμ (f^[m] a)) hpersist N.le_succ
  rw [← Function.iterate_succ_apply' f N]
  exact hstay N hN.symm

/-- **Finite iteration from the empty set reaches a fixed point.** Let $\alpha$ be a finite type
with $|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$ that is
monotone for inclusion, and let $\mathrm{lfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\emptyset)$ be the
result of applying $f$ to $\emptyset$ $|\alpha|$ times. Then $\mathrm{lfp}_{\mathrm{fin}}(f)$ is a
fixed point of $f$, that is, $f(\mathrm{lfp}_{\mathrm{fin}}(f)) = \mathrm{lfp}_{\mathrm{fin}}(f)$.

The iterates of $f$ from $\emptyset$ form an increasing chain, and until it stabilizes each step
strictly increases the cardinality, which is bounded by $|\alpha|$. -/
theorem lfpFin_fixed {f : Finset α → Finset α} (hf : Monotone f) :
    f (lfpFin f) = lfpFin f := by
  classical
  have hchain := hf.monotone_iterate_of_le_map (Finset.empty_subset (f ∅))
  exact iterate_fixed_of_measure Finset.card (Fintype.card α) Finset.card_le_univ
    fun n hne => Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hchain n.le_succ, hne.symm⟩)

/-- **Finite iteration from the whole type reaches a fixed point.** Let $\alpha$ be a finite type
with $|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$ that is
monotone for inclusion, and let $\mathrm{gfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\alpha)$ be the
result of applying $f$ to $\alpha$ $|\alpha|$ times. Then $\mathrm{gfp}_{\mathrm{fin}}(f)$ is a
fixed point of $f$, that is, $f(\mathrm{gfp}_{\mathrm{fin}}(f)) = \mathrm{gfp}_{\mathrm{fin}}(f)$.

The iterates of $f$ from $\alpha$ form a decreasing chain, and until it stabilizes each step
strictly decreases the cardinality. -/
theorem gfpFin_fixed {f : Finset α → Finset α} (hf : Monotone f) :
    f (gfpFin f) = gfpFin f := by
  classical
  have hchain := hf.antitone_iterate_of_map_le (Finset.subset_univ (f Finset.univ))
  exact iterate_fixed_of_measure (fun Z => Zᶜ.card) (Fintype.card α)
    (fun Z => Finset.card_le_univ Zᶜ)
    fun n hne => Finset.card_lt_card (Finset.compl_ssubset_compl.mpr
      (Finset.ssubset_iff_subset_ne.mpr ⟨hchain n.le_succ, hne⟩))

/-- **The finite least fixed point lies in every pre-fixed point.** Let $\alpha$ be a finite type
with $|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$ that is
monotone for inclusion, and let $\mathrm{lfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\emptyset)$ be the
result of applying $f$ to $\emptyset$ $|\alpha|$ times. If $Z \subseteq \alpha$ satisfies
$f(Z) \subseteq Z$, then $\mathrm{lfp}_{\mathrm{fin}}(f) \subseteq Z$.

Every iterate of $f$ from $\emptyset$ is contained in $Z$, by induction. -/
theorem lfpFin_le {f : Finset α → Finset α} (hf : Monotone f)
    {Z : Finset α} (hZ : f Z ⊆ Z) : lfpFin f ⊆ Z := by
  have key : ∀ n, f^[n] (∅ : Finset α) ⊆ Z := by
    intro n
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hf ih).trans hZ
  exact key _

/-- **Every post-fixed point lies in the finite greatest fixed point.** Let $\alpha$ be a finite
type with $|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$
that is monotone for inclusion, and let $\mathrm{gfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\alpha)$ be
the result of applying $f$ to $\alpha$ $|\alpha|$ times. If $Z \subseteq \alpha$ satisfies
$Z \subseteq f(Z)$, then $Z \subseteq \mathrm{gfp}_{\mathrm{fin}}(f)$.

$Z$ is contained in every iterate of $f$ from $\alpha$, by induction. -/
theorem le_gfpFin {f : Finset α → Finset α} (hf : Monotone f)
    {Z : Finset α} (hZ : Z ⊆ f Z) : Z ⊆ gfpFin f := by
  have key : ∀ n, Z ⊆ f^[n] (Finset.univ : Finset α) := by
    intro n
    induction n with
    | zero => exact Finset.subset_univ _
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hZ.trans (hf ih)
  exact key _

end FiniteIteration

section Bridge

variable {α : Type*}

/-- **Finset and predicate iterations from the bottom agree.** Let $\alpha$ be a type, let $f$ map
finite subsets of $\alpha$ to finite subsets of $\alpha$, and let $F$ map predicates on $\alpha$
to predicates on $\alpha$. For a finite set $Z \subseteq \alpha$ write $P_Z$ for the predicate
$t \mapsto t \in Z$, and suppose that for every finite $Z \subseteq \alpha$ and every
$s \in \alpha$, $s \in f(Z)$ if and only if $F(P_Z)(s)$ holds. Write $f^n$ and $F^n$ for the
$n$-fold iterates and $\bot$ for the predicate that is false everywhere. Then for every
$n \in \mathbb{N}$ and every $s \in \alpha$, $s \in f^n(\emptyset)$ if and only if $F^n(\bot)(s)$
holds. -/
theorem mem_finset_iterate_iff {F : (α → Prop) → α → Prop}
    {f : Finset α → Finset α}
    (hbridge : ∀ Z s, s ∈ f Z ↔ F (fun t => t ∈ Z) s) :
    ∀ n s, s ∈ f^[n] ∅ ↔ (F^[n] (fun _ => False)) s := by
  intro n
  induction n with
  | zero =>
      intro s
      show s ∈ (∅ : Finset α) ↔ False
      simp
  | succ n ih =>
      intro s
      have hfun : (fun t => t ∈ f^[n] (∅ : Finset α)) =
          F^[n] (fun _ => False) :=
        funext fun t => propext (ih t)
      simp only [Function.iterate_succ_apply']
      rw [hbridge, hfun]

variable [Fintype α]

/-- **Finset and predicate iterations from the top agree.** Let $\alpha$ be a finite type, let $f$
map subsets of $\alpha$ to subsets of $\alpha$, and let $F$ map predicates on $\alpha$ to
predicates on $\alpha$. For $Z \subseteq \alpha$ write $P_Z$ for the predicate
$t \mapsto t \in Z$, and suppose that for every $Z \subseteq \alpha$ and every $s \in \alpha$,
$s \in f(Z)$ if and only if $F(P_Z)(s)$ holds. Write $f^n$ and $F^n$ for the $n$-fold iterates
and $\top$ for the predicate that is true everywhere. Then for every $n \in \mathbb{N}$ and every
$s \in \alpha$, $s \in f^n(\alpha)$ if and only if $F^n(\top)(s)$ holds. -/
theorem mem_finset_iterate_univ_iff {F : (α → Prop) → α → Prop}
    {f : Finset α → Finset α}
    (hbridge : ∀ Z s, s ∈ f Z ↔ F (fun t => t ∈ Z) s) :
    ∀ n s, s ∈ f^[n] Finset.univ ↔ (F^[n] (fun _ => True)) s := by
  intro n
  induction n with
  | zero =>
      intro s
      show s ∈ (Finset.univ : Finset α) ↔ True
      simp
  | succ n ih =>
      intro s
      have hfun : (fun t => t ∈ f^[n] (Finset.univ : Finset α)) =
          F^[n] (fun _ => True) :=
        funext fun t => propext (ih t)
      simp only [Function.iterate_succ_apply']
      rw [hbridge, hfun]

/-- **A pre-fixed iterate from the bottom is the least fixed point.** Let $g$ be a monotone map
on a complete lattice $L$ and $N \in \mathbb{N}$, and suppose $g(g^N(\bot)) \le g^N(\bot)$. Then
the least fixed point of $g$ is $g^N(\bot)$.

Park induction gives $\mathrm{lfp}(g) \le g^N(\bot)$, and every iterate $g^n(\bot)$ lies below
$\mathrm{lfp}(g)$ by induction on $n$. -/
private theorem lfp_eq_iterate_bot {L : Type*} [CompleteLattice L] (g : L →o L) {N : ℕ}
    (hN : g (g^[N] ⊥) ≤ g^[N] ⊥) : g.lfp = g^[N] ⊥ := by
  have key : ∀ n, g^[n] ⊥ ≤ g.lfp := by
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact g.map_le_lfp ih
  exact le_antisymm (g.lfp_le hN) (key N)

/-- **Finite iteration computes the least fixed point.** Let $\alpha$ be a finite type with
$|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$ that is
monotone for inclusion, and let $\mathrm{lfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\emptyset)$ be the
result of applying $f$ to $\emptyset$ $|\alpha|$ times. Let $F$ be a map from predicates on $\alpha$
to predicates on $\alpha$ that is monotone for the pointwise order. For $Z \subseteq \alpha$
write $P_Z$ for the predicate $t \mapsto t \in Z$, and suppose that for every $Z \subseteq \alpha$
and every $s \in \alpha$, $s \in f(Z)$ if and only if $F(P_Z)(s)$ holds. Then for every
$s \in \alpha$, $s \in \mathrm{lfp}_{\mathrm{fin}}(f)$ if and only if $s$ satisfies the least
fixed point of $F$ in the complete lattice of predicates on $\alpha$.

One inclusion is iteration into the fixed point; the other is Park induction: the
$|\alpha|$-th iterate of $F$ from the everywhere-false predicate is pre-fixed because the
corresponding iterate of $f$ has stabilized, transported through the hypothesis relating $f$
and $F$. -/
theorem mem_lfpFin_iff_lfp {F : (α → Prop) → α → Prop}
    {f : Finset α → Finset α}
    (hfm : Monotone f) (hFm : Monotone F)
    (hbridge : ∀ Z s, s ∈ f Z ↔ F (fun t => t ∈ Z) s) (s : α) :
    s ∈ lfpFin f ↔
      (⟨F, hFm⟩ : (α → Prop) →o (α → Prop)).lfp s := by
  have hpre : F (F^[Fintype.card α] (fun _ => False)) ≤
      F^[Fintype.card α] (fun _ => False) := by
    intro t ht
    have h1 : (F^[Fintype.card α + 1] (fun _ => False)) t := by
      simp only [Function.iterate_succ_apply']
      exact ht
    have h2 : t ∈ f^[Fintype.card α + 1] (∅ : Finset α) :=
      (mem_finset_iterate_iff hbridge _ t).mpr h1
    have h3 : f^[Fintype.card α + 1] (∅ : Finset α) =
        f^[Fintype.card α] ∅ := by
      rw [Function.iterate_succ_apply']
      exact lfpFin_fixed hfm
    rw [h3] at h2
    exact (mem_finset_iterate_iff hbridge _ t).mp h2
  rw [lfp_eq_iterate_bot _ hpre]
  exact mem_finset_iterate_iff hbridge _ s

/-- **Finite iteration computes the greatest fixed point.** Let $\alpha$ be a finite type with
$|\alpha|$ elements, let $f$ be a map from subsets of $\alpha$ to subsets of $\alpha$ that is
monotone for inclusion, and let $\mathrm{gfp}_{\mathrm{fin}}(f) = f^{|\alpha|}(\alpha)$ be the
result of applying $f$ to $\alpha$ $|\alpha|$ times. Let $F$ be a map from predicates on $\alpha$
to predicates on $\alpha$ that is monotone for the pointwise order. For $Z \subseteq \alpha$
write $P_Z$ for the predicate $t \mapsto t \in Z$, and suppose that for every $Z \subseteq \alpha$
and every $s \in \alpha$, $s \in f(Z)$ if and only if $F(P_Z)(s)$ holds. Then for every
$s \in \alpha$, $s \in \mathrm{gfp}_{\mathrm{fin}}(f)$ if and only if $s$ satisfies the greatest
fixed point of $F$ in the complete lattice of predicates on $\alpha$.

This is dual to the corresponding statement for least fixed points. -/
theorem mem_gfpFin_iff_gfp {F : (α → Prop) → α → Prop}
    {f : Finset α → Finset α}
    (hfm : Monotone f) (hFm : Monotone F)
    (hbridge : ∀ Z s, s ∈ f Z ↔ F (fun t => t ∈ Z) s) (s : α) :
    s ∈ gfpFin f ↔
      (⟨F, hFm⟩ : (α → Prop) →o (α → Prop)).gfp s := by
  have hpost : F^[Fintype.card α] (fun _ => True) ≤
      F (F^[Fintype.card α] (fun _ => True)) := by
    intro t ht
    have h2 : t ∈ f^[Fintype.card α] (Finset.univ : Finset α) :=
      (mem_finset_iterate_univ_iff hbridge _ t).mpr ht
    have h3 : f^[Fintype.card α + 1] (Finset.univ : Finset α) =
        f^[Fintype.card α] Finset.univ := by
      rw [Function.iterate_succ_apply']
      exact gfpFin_fixed hfm
    have h2' : t ∈ f^[Fintype.card α + 1]
        (Finset.univ : Finset α) := by
      rwa [h3]
    have h1 : (F^[Fintype.card α + 1] (fun _ => True)) t :=
      (mem_finset_iterate_univ_iff hbridge _ t).mp h2'
    simpa only [Function.iterate_succ_apply'] using h1
  -- the greatest fixed point of `F` is the least fixed point of its order dual
  have hgfp : (⟨F, hFm⟩ : (α → Prop) →o (α → Prop)).gfp =
      F^[Fintype.card α] (fun _ => True) :=
    lfp_eq_iterate_bot (OrderHom.dual ⟨F, hFm⟩) hpost
  rw [hgfp]
  exact mem_finset_iterate_univ_iff hbridge _ s

end Bridge

end Finset
