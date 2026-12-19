/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SignalingBeliefs
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-!
# Competitive wages and binary education signals

**Education can distinguish worker types.** The available levels are zero and $e$; productivity
is either $l$ or $h$, with $0<l<h$. Employers observe education, not productivity. A wage must
equal mean productivity under the belief at that signal. Under this pricing rule, pooling at
zero is possible, and separation by the costly signal is possible exactly in a closed interval.
The wage restriction is part of the model, not an unrestricted employer best-response condition.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, Spence signaling game. The explicit conditional-mean wage
rule and the characterization including off-path beliefs for two fixed signals are formalized here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EducationSignaling

open Convexity Finset MathlibExt.Probability.Statistics.Bayesian

/-- **Hidden productivity.** For real parameters $l,h$, the low type (false) produces $l$ and
the high type (true) produces $h$. The economic conclusions use $0<l<h$.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the two possible worker types. -/
def productivity (l h : ℝ) (t : Bool) : ℝ := if t then h else l

/-- **Binary education technology.** The worker privately observes a type drawn from $p$.
Signal false has level zero and true has level $e$. With wage $w$ and productivity $v$, the
worker receives $w$ minus the education level divided by $v$, while employer profit is $v-w$.
The payoff table alone does not impose competitive pricing.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241; the table uses two fixed levels and represents wages as reals. -/
noncomputable def game (p : StdSimplex ℝ Bool) (l h e : ℝ) : SignalingGame Bool Bool ℝ where
  prior := p.weights
  prior_nonneg := p.weights_nonneg
  sum_prior := p.total_of_fintype
  senderPayoff t m w := w - (if m then e else 0) / productivity l h t
  receiverPayoff t _ w := productivity l h t - w

/-- **Competitive wage.** A posterior probability vector $b$ gives the admissible wage
$b(L)l+b(H)h$. This condition prices labor at conditional mean productivity; it does not
optimize the wage over all real numbers for an employer with a fixed worker.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the pooling and distinguishing wages; the posterior-mean
rule at both observed and unobserved signals is specified here. -/
def meanWage (l h : ℝ) (b : StdSimplex ℝ Bool) : ℝ := ∑ t, b.weights t * productivity l h t

/-- **Competitive signaling assessment.** Fix the prior $p$, productivities $l,h$, the upper
education level $e$, a pure signal policy $s$, normalized beliefs $b(m)$ and wages $w(m)$.
At each signal, the belief times the signal probability must reproduce the joint type-signal
masses, and the wage must equal mean productivity under that belief. Each type weakly prefers
its prescribed signal to every lottery over the two levels, holding wages fixed. At an unsent
signal Bayes' mass equation imposes no restriction on the normalized belief.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the worker incentives and wage interpretation; the
binary-signal assessment with explicit competitive pricing and off-path beliefs is defined here. -/
def IsCompetitiveAssessment (p : StdSimplex ℝ Bool) (l h e : ℝ) (s : Bool → Bool)
    (b : Bool → StdSimplex ℝ Bool) (w : Bool → ℝ) : Prop :=
  (∀ m, (game p l h e).IsBayesConsistentAt (fun t a => if a = s t then 1 else 0) m (b m).weights) ∧
    (∀ m, w m = meanWage l h (b m)) ∧ ∀ t (q : StdSimplex ℝ Bool),
      (game p l h e).senderValue (fun _ => q.weights) w t ≤
        (game p l h e).senderPayoff t (s t) (w (s t))

private theorem lottery_iff (G : SignalingGame Bool Bool ℝ) (s : Bool → Bool) (w : Bool → ℝ) :
    (∀ t (q : StdSimplex ℝ Bool), G.senderValue (fun _ => q.weights) w t ≤
        G.senderPayoff t (s t) (w (s t))) ↔
      ∀ t m, G.senderPayoff t m (w m) ≤ G.senderPayoff t (s t) (w (s t)) := by
  constructor
  · intro H t m
    simpa [SignalingGame.senderValue, StdSimplex.weights_single, Finsupp.single_apply, ite_mul]
      using H t (StdSimplex.single m)
  · intro H t q
    exact G.senderValue_le_of_forall ⟨q.weights_nonneg, q.total_of_fintype⟩ (H t)

private theorem mean_single (l h : ℝ) (t : Bool) :
    meanWage l h (StdSimplex.single t) = productivity l h t := by
  simp [meanWage, StdSimplex.weights_single, Finsupp.single_apply, ite_mul]

private theorem revealing_belief (p : StdSimplex ℝ Bool) (hp : ∀ t, 0 < p.weights t)
    (l h e : ℝ) (s : Bool → Bool) (hs : Function.Injective s) (t : Bool) (b : StdSimplex ℝ Bool) :
    (game p l h e).IsBayesConsistentAt (fun z a => if a = s z then 1 else 0) (s t) b.weights ↔
      b = StdSimplex.single t := by
  rw [SignalingGame.isBayesConsistentAt_iff]
  have mass : finiteEvidence (game p l h e).prior (fun z => if s t = s z then 1 else 0) =
      p.weights t := by simp [finiteEvidence, game, hs.eq_iff, mul_ite]
  rw [mass]
  have pt (z : Bool) : (StdSimplex.single (R := ℝ) t).weights z * p.weights t =
      (game p l h e).prior z * (if s t = s z then 1 else 0) := by
    by_cases he : t = z <;> simp [game, StdSimplex.weights_single, he, hs.eq_iff]
  exact ⟨fun H => by ext z; exact mul_right_cancel₀ (hp t).ne' ((H z).trans (pt z).symm),
    fun H => H ▸ pt⟩

/-- **Separation interval and prices.** Suppose $0<l<h$ and both types have positive prior
mass. For the policy sending low to zero and high to $e$, competitive assessment is equivalent
to three requirements: each signal identifies its corresponding type, wages are $l$ and $h$
respectively, and $l(h-l)\le e\le h(h-l)$. Both endpoints are allowed. The interval forces
$e>0$, so its two education levels are distinct.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for separation and its weak incentive bounds; the simultaneous
belief, wage and sender-optimality characterization under competitive pricing is proved here. -/
theorem separating_iff (p : StdSimplex ℝ Bool) (hp : ∀ t, 0 < p.weights t)
    {l h : ℝ} (hl : 0 < l) (hlh : l < h) (e : ℝ) (b : Bool → StdSimplex ℝ Bool) (w : Bool → ℝ) :
    IsCompetitiveAssessment p l h e id b w ↔
      (∀ m, b m = StdSimplex.single m) ∧ w = productivity l h ∧
        l * (h - l) ≤ e ∧ e ≤ h * (h - l) := by
  have lo : h - e / l ≤ l ↔ l * (h - l) ≤ e := by
    calc h - e / l ≤ l ↔ h - l ≤ e / l := by constructor <;> intro H <;> linarith
      _ ↔ _ := by rw [le_div_iff₀ hl, mul_comm]
  have hi : l ≤ h - e / h ↔ e ≤ h * (h - l) := by
    calc l ≤ h - e / h ↔ e / h ≤ h - l := by constructor <;> intro H <;> linarith
      _ ↔ _ := by rw [div_le_iff₀ (hl.trans hlh), mul_comm]
  have ic : (∀ t m, (game p l h e).senderPayoff t m (productivity l h m) ≤
      (game p l h e).senderPayoff t (id t) (productivity l h (id t))) ↔
      l * (h - l) ≤ e ∧ e ≤ h * (h - l) := by
    simp only [Bool.forall_bool, game, productivity, id_eq, Bool.false_eq_true, ↓reduceIte,
      zero_div, sub_zero, le_refl, true_and, and_true, lo, hi]
  rw [IsCompetitiveAssessment, lottery_iff]
  constructor
  · rintro ⟨H, hw, hs⟩
    have hb m := (revealing_belief p hp l h e id Function.injective_id m (b m)).mp (H m)
    have he : w = productivity l h := funext fun m => (hw m).trans (by rw [hb m, mean_single])
    exact ⟨hb, he, ic.mp (he ▸ hs)⟩
  · rintro ⟨hb, rfl, bounds⟩
    exact ⟨fun m => (revealing_belief p hp l h e id Function.injective_id m (b m)).mpr (hb m),
      fun m => by rw [hb m, mean_single], ic.mpr bounds⟩

/-- **Boundary indifference.** At the separating wages $l,h$, for $0<l<h$, the low type is
indifferent between its two signals exactly at $e=l(h-l)$. The high type is indifferent exactly
at $e=h(h-l)$. Indifference, rather than a strict preference, suffices for the sender condition.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the separating inequalities; the endpoint equalities
for the two realized utilities are proved here. -/
theorem separating_indifference (p : StdSimplex ℝ Bool) {l h : ℝ}
    (hl : 0 < l) (hlh : l < h) (e : ℝ) :
    ((game p l h e).senderPayoff false false l = (game p l h e).senderPayoff false true h ↔
      e = l * (h - l)) ∧
    ((game p l h e).senderPayoff true true h = (game p l h e).senderPayoff true false l ↔
      e = h * (h - l)) := by
  have hh := hl.trans hlh
  simp only [game, productivity, Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero]
  constructor <;> constructor <;> intro H <;> field_simp at * <;> nlinarith

private theorem pool_bayes (p : StdSimplex ℝ Bool) (l h e : ℝ) (b : Bool → StdSimplex ℝ Bool) :
    (∀ m, (game p l h e).IsBayesConsistentAt (fun _ a => if a = false then 1 else 0) m
      (b m).weights) ↔ b false = p := by
  simp only [Bool.forall_bool, SignalingGame.isBayesConsistentAt_iff]
  have tot := p.total_of_fintype
  rw [Fintype.sum_bool] at tot
  suffices H : ((b false).weights false = p.weights false ∧
      (b false).weights true = p.weights true) ↔ b false = p by
    simpa [game, finiteEvidence, tot] using H
  constructor
  · rintro ⟨h₀, h₁⟩
    ext t
    cases t <;> assumption
  · intro he
    simp [he]

/-- **Pooling at zero education.** For $0<l<h$ and $e\ge0$, both types can choose zero
education under competitive pricing. More precisely, this policy with beliefs $b$ and wages $w$
is an assessment exactly when the on-path belief is the prior, each wage equals its belief's
mean productivity, and $w(1)-e/h\le w(0)$. The last inequality deters the high type from the
unused signal and then also deters the low type. Bayes' rule does not determine $b(1)$.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for pooling and the prior-average wage; the off-path
conditions for pooling at the lower of two fixed levels are derived here. -/
theorem pooling_iff (p : StdSimplex ℝ Bool) {l h e : ℝ} (hl : 0 < l) (hlh : l < h)
    (he : 0 ≤ e) (b : Bool → StdSimplex ℝ Bool) (w : Bool → ℝ) :
    IsCompetitiveAssessment p l h e (fun _ => false) b w ↔ b false = p ∧
      (∀ m, w m = meanWage l h (b m)) ∧ w true - e / h ≤ w false := by
  rw [IsCompetitiveAssessment, pool_bayes, lottery_iff]
  have hc : e / h ≤ e / l := div_le_div_of_nonneg_left he hl hlh.le
  simp only [Bool.forall_bool, game, productivity, Bool.false_eq_true, ↓reduceIte, zero_div,
    sub_zero, le_refl, true_and]
  grind

/-- **Which separating policies are feasible?** Fix a full-support prior, productivities
$0<l<h$ and an upper education level $e\ge0$. A pure policy that sends distinct signals for
the two types admits a competitive assessment against all worker lotteries if and only if it
assigns education to the high type, no education to the low type, and $l(h-l)\le e\le h(h-l)$.
In particular the reverse assignment cannot be sustained by different on-path beliefs.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the low and high education assignments and interval;
necessity over all injective binary policies under competitive pricing is proved here. -/
theorem exists_assessment_of_injective_iff (p : StdSimplex ℝ Bool) (hp : ∀ t, 0 < p.weights t)
    {l h e : ℝ} (hl : 0 < l) (hlh : l < h) (he : 0 ≤ e) (s : Bool → Bool)
    (hs : Function.Injective s) :
    (∃ b w, IsCompetitiveAssessment p l h e s b w) ↔
      s = id ∧ l * (h - l) ≤ e ∧ e ≤ h * (h - l) := by
  constructor
  · rintro ⟨b, w, H⟩
    have wage (t : Bool) : w (s t) = productivity l h t := by
      have eq := (revealing_belief p hp l h e s hs t _).mp (H.1 (s t))
      rw [H.2.1, eq, mean_single]
    have diff := hs.ne (by decide : true ≠ false)
    have ordered : s = id := by
      cases h₀ : s false <;> cases h₁ : s true
      · exact (diff (h₁.trans h₀.symm)).elim
      · funext t; cases t <;> assumption
      · have ic := (lottery_iff _ s w).mp H.2.2 false (s true)
        rw [wage true, wage false, h₀, h₁] at ic
        simp only [game, productivity, Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero] at ic
        linarith [div_nonneg he hl.le]
      · exact (diff (h₁.trans h₀.symm)).elim
    subst s
    exact ⟨rfl, ((separating_iff p hp hl hlh e b w).mp H).2.2⟩
  · rintro ⟨rfl, bounds⟩
    exact ⟨StdSimplex.single, productivity l h,
      (separating_iff p hp hl hlh e _ _).mpr ⟨fun _ => rfl, rfl, bounds⟩⟩

/-- **Coexisting signal patterns.** For any full-support prior on two productivities $0<l<h$,
there is a strictly positive upper education level at which both zero-education pooling and
truthful separation withstand all worker lotteries. Pooling uses the prior after either signal
and a constant prior-mean wage; separation uses point beliefs and wages equal to the identified
productivities. These are assessments under the wage rule, not equilibria of unrestricted pricing.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for existence of pooling and separation; the common binary
menu and the specified competitive assessments are proved here. -/
theorem exists_pooling_and_separating (p : StdSimplex ℝ Bool) (hp : ∀ t, 0 < p.weights t)
    {l h : ℝ} (hl : 0 < l) (hlh : l < h) : ∃ e : ℝ, 0 < e ∧
      IsCompetitiveAssessment p l h e (fun _ => false) (fun _ => p) (fun _ => meanWage l h p) ∧
      IsCompetitiveAssessment p l h e id StdSimplex.single (productivity l h) := by
  let e := l * (h-l)
  have hpos : 0 < e := mul_pos hl (sub_pos.mpr hlh)
  refine ⟨e, hpos, (pooling_iff p hl hlh hpos.le _ _).mpr ⟨rfl, fun _ => rfl, ?_⟩,
    (separating_iff p hp hl hlh e _ _).mpr ⟨fun _ => rfl, rfl, le_rfl, ?_⟩⟩
  · exact sub_le_self _ (div_nonneg hpos.le (hl.trans hlh).le)
  · exact mul_le_mul_of_nonneg_right hlh.le (sub_nonneg.mpr hlh.le)

end MathlibExt.GameTheory.EducationSignaling
