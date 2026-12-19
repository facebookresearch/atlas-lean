/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.RobertsonWebb
import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Probability.CDF
import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-! # A rotating three-slice procedure on a circle -/

@[expose] public section

open Set Finset

namespace MathlibExt.GameTheory.FairDivision.RoundCake

/-- **Cumulative values in clockwise turns.**
A normalized nonatomic angular valuation is represented by a continuous nondecreasing function
$F$ on the real covering line, with $F(0)=0$ and $F(x+1)=F(x)+1$. One turn has length one;
an arc swept from $a$ to $b$ with $a\le b\le a+1$ has value $F(b)-F(a)$. The cumulative
function may be constant on whole subarcs.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2, p. 203, permits the circle version of the round cake. The real lift and choice
of angular origin are the representation used here. -/
structure Value where
  cum : ℝ → ℝ
  cont : Continuous cum
  mono : Monotone cum
  zero : cum 0 = 0
  turn : ∀ x, cum (x + 1) = cum x + 1

open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MeasureTheory ProbabilityTheory

/-- **Lifting a cut-open circle valuation.**
Use clockwise turns in $[0,1]$ from a fixed origin to describe a circular cake, identifying
its endpoints. Given a probability measure $V$ supported on that interval with zero mass at
points, the lifted cumulative value at $x$ is the integer number of turns $\lfloor x\rfloor$
plus the value of $(0,x-\lfloor x\rfloor]$. This defines a normalized continuous angular
valuation even when arcs of positive length have value zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.1, p. 194, uses normalized continuous cumulative valuations; Exercise 11.2, p. 203, allows
the circle model. The lifting formula and its continuity at the seam are derived here. -/
noncomputable def Value.ofCutInterval (V : RWValuation) : Value where
  cum x := (⌊x⌋ : ℤ) + V.eval 0 (Int.fract x)
  zero := by simp [V.eval_self]
  turn x := by rw [Int.floor_add_one, Int.fract_add_one]; push_cast; ring
  mono := by
    intro x y h
    have hfl := Int.floor_mono h
    rcases eq_or_lt_of_le hfl with e | lt
    · exact add_le_add (by rw [e]) (V.eval_mono_right (by simp only [Int.fract, e]; linarith))
    · have gap : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast lt
      have v := (V.eval_mono_right (x := 0) (Int.fract_lt_one x).le).trans V.eval_zero_one.le
      linarith [V.eval_nonneg 0 (Int.fract y)]
  cont := by
    have := V.probability
    have := V.nullSingleton
    have hc : Continuous (cdf V.measure) := continuous_iff_continuousAt.mpr fun t =>
      (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
        _ _).2 (NullSingletonClass.measure_singleton t)
    have ev : ContinuousOn (V.eval 0) (Icc (0 : ℝ) 1) := by
      apply (hc.sub (continuous_const (y := cdf V.measure 0))).continuousOn.congr
      intro t ht
      change (V.measure (Set.Ioc 0 t)).toReal = cdf V.measure t - cdf V.measure 0
      rw [MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf V.measure).mono ht.1))]
    have C := (ev.sub continuousOn_id).comp_fract'' (by simp [V.eval_self, V.eval_zero_one])
    apply (continuous_id.add C).congr
    intro x
    change x + (V.eval 0 (Int.fract x) - Int.fract x) = (⌊x⌋ : ℝ) + V.eval 0 (Int.fract x)
    rw [Int.fract]; ring

/-- **A legal rotation of three radial cuts.**
Knife $j$, for $j=0,1,2$, has lifted angle $a_j(t)$ in turns, continuous and nondecreasing in
real time. The protocol uses $0\le t\le1$: the angles satisfy $a_0\le a_1\le a_2\le a_0+1$.
At the finish they occupy the three next starting angles in cyclic order, with the wrap taken
one turn higher. Whenever one reaches its finish during play, all three have arrived. Angles
outside the play interval are immaterial; stationary motion is allowed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2, p. 203, gives the simultaneous arrival rule. The time interval, ordered lifts
and explicit treatment of a stationary cut are modeling choices here. -/
structure Motion where
  angle : Fin 3 → ℝ → ℝ
  cont : ∀ j, Continuous (angle j)
  mono : ∀ j, Monotone (angle j)
  order : ∀ t ∈ Icc (0 : ℝ) 1, angle 0 t ≤ angle 1 t ∧ angle 1 t ≤ angle 2 t ∧
    angle 2 t ≤ angle 0 t + 1
  end0 : angle 0 1 = angle 1 0
  end1 : angle 1 1 = angle 2 0
  end2 : angle 2 1 = angle 0 0 + 1
  together : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, angle i t = angle i 1 → angle j t = angle j 1

/-- **Values of the three clockwise slices.**
For a normalized angular valuation $V$ with continuous cumulative function and a legal rotation
$m$, at time $t\in[0,1]$ label the arcs by their starting knives $0,1,2$. The first two end
at the next knife; the last ends one turn above the first knife. Each value is the cumulative
increment across those endpoints. This formula extends to all real $t$; play uses only the
unit interval.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2, p. 203, describes the three slices. The labeled value function is defined here. -/
noncomputable def values (V : Value) (m : Motion) (t : ℝ) : Fin 3 → ℝ :=
  ![V.cum (m.angle 1 t) - V.cum (m.angle 0 t), V.cum (m.angle 2 t) - V.cum (m.angle 1 t),
    V.cum (m.angle 0 t + 1) - V.cum (m.angle 2 t)]

private theorem quantiles (V : Value) : ∃ q : ℝ → ℝ, StrictMono q ∧
    (∀ u, IsLeast {z | V.cum z = u} (q u)) ∧ (∀ u, q (u + 1) = q u + 1) := by
  have per : Function.Periodic (fun x => V.cum x - x) 1 := fun x => by dsimp; rw [V.turn]; ring
  have atInt (k : ℤ) : V.cum (k : ℝ) = k := by
    have h := per.int_mul_eq k
    simpa [V.zero, sub_eq_zero] using h
  have least (u : ℝ) : ∃ a, IsLeast {z | V.cum z = u} a := by
    obtain ⟨l, hl⟩ := exists_int_lt u
    obtain ⟨r, hr⟩ := exists_int_gt u
    have hv : u ∈ Icc (V.cum l) (V.cum r) := by simpa [atInt] using And.intro hl.le hr.le
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc (hl.trans hr).le V.cont.continuousOn hv
    have hK : IsCompact (Icc (l : ℝ) r ∩ {x | V.cum x = u}) :=
      isCompact_Icc.inter_right (isClosed_eq V.cont continuous_const)
    obtain ⟨a, ha, hmin⟩ := hK.exists_isLeast ⟨z, hz, he⟩
    refine ⟨a, ha.2, fun x hx => ?_⟩
    by_cases h : (r : ℝ) < x
    · exact ha.1.2.trans h.le
    · apply hmin ⟨⟨?_, le_of_not_gt h⟩, hx⟩
      exact (V.mono.reflect_lt (show V.cum l < V.cum x by rw [atInt, hx]; exact hl)).le
  choose q hq using least
  have value u : V.cum (q u) = u := (hq u).1
  refine ⟨q, fun a b h => V.mono.reflect_lt (by rwa [value, value]), hq, ?_⟩
  intro u
  apply (hq (u + 1)).unique
  refine ⟨by change V.cum (q u + 1) = _; rw [V.turn, (hq u).1], fun z hz => ?_⟩
  have h := V.turn (z - 1)
  have he : V.cum (z - 1) = u := by change V.cum z = u + 1 at hz; simp at h; linarith
  linarith [(hq u).2 he]

-- Parameterize discontinuous quantiles by their sum, then fill gaps continuously. Each
-- coordinate increases by at most the sum increment, so the one-sided cones interpolate it.
private theorem interpolate (p : Fin 3 → ℝ → ℝ) (hp : ∀ i, Monotone (p i)) :
    ∃ g : Fin 3 → ℝ → ℝ, (∀ i, Continuous (g i)) ∧ (∀ i, Monotone (g i)) ∧
      ∀ i u, g i (∑ j, p j u) = p i u := by
  let S u := ∑ j, p j u
  let cone i s u := p i u - max 0 (S u - s)
  let g i s := ⨆ u, cone i s u
  have hit i v u : cone i (S v) u ≤ p i v := by
    rcases le_total u v with h | h
    · exact (sub_le_self _ (le_max_left ..)).trans (hp i h)
    · have d := single_le_sum (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j => p j u - p j v) (fun j _ => sub_nonneg.mpr (hp j h)) (mem_univ i)
      rw [sum_sub_distrib] at d
      dsimp [cone, S]; linarith [le_max_right 0 (S u - S v)]
  have move i a b u : cone i a u ≤ cone i b u + |a-b| := by
    dsimp [cone]; rcases le_total 0 (S u - b) with h | h
    · rw [max_eq_right h]; linarith [le_max_right 0 (S u - a), le_abs_self (a-b)]
    · rw [max_eq_left h]; linarith [le_max_left 0 (S u - a), abs_nonneg (a-b)]
  have bounded i t : BddAbove (Set.range (cone i t)) := by
    refine ⟨p i 0 + |t - S 0|, ?_⟩; rintro _ ⟨u, rfl⟩
    linarith [move i t (S 0) u, hit i 0 u]
  have below i s u : cone i s u ≤ g i s := le_ciSup (bounded i s) u
  refine ⟨g, fun i => (LipschitzWith.of_le_add_mul 1 (fun a b => ?_)).continuous, ?_, ?_⟩
  · apply ciSup_le; intro u; simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    linarith [move i a b u, below i b u]
  · intro i a b h; apply ciSup_le; intro u
    exact (sub_le_sub_left (max_le_max_left 0 (sub_le_sub_left h _)) _).trans (below i b u)
  · intro i u; exact (ciSup_le (hit i u)).antisymm (by simpa [cone] using below i (S u) u)

/-- **The cutter can keep all three rotating slices equal.**
On the angular circle let the cutter have a normalized valuation with continuous nondecreasing
lift $F$, with no assumption of positive value on every arc. There is a legal continuous
clockwise motion, with all knives arriving at their respective next starting positions
together, such that at every play time each labeled slice has value exactly $1/3$ for the
cutter. Thus any stopping time and any two earlier choices leave a most-valued slice.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2 and hint, p. 203, propose maintaining three equal values. The continuous motion
in lifted angles, including its construction across flat cumulative values, is proved here. -/
theorem exists_equal_motion (V : Value) :
    ∃ m : Motion, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, values V m t j = 1/3 := by
  obtain ⟨q, strict, least, qturn⟩ := quantiles V
  let b (j : Fin 3) := (j.val : ℝ) / 3
  let p (j : Fin 3) (u : ℝ) := q (u + b j)
  have hp j : Monotone (p j) := fun _ _ h => strict.monotone (add_le_add_left h _)
  let S u := ∑ j, p j u
  obtain ⟨g, cont, mono, through⟩ := interpolate p hp
  let clock (t : ℝ) := S 0 + (S (1/3) - S 0) * t
  have clock_mono : Monotone clock := by
    have : S 0 ≤ S (1/3) := sum_le_sum fun j _ => hp j (by norm_num)
    exact fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr this)) _
  let a (j : Fin 3) (t : ℝ) := g j (clock t)
  have start j : a j 0 = p j 0 := by simp [a, clock, S, through]
  have finish j : a j 1 = p j (1/3) := by simpa [a, clock, S] using through j (1/3)
  have readout j u : V.cum (g j (S u)) = u + b j := by
    rw [show g j (S u) = p j u from through j u]; exact (least _).1
  have sync t (i j : Fin 3) : V.cum (a i t) - b i ≤ V.cum (a j t) - b j := by
    by_contra! h
    obtain ⟨u, hju, hui⟩ := exists_between h
    rcases le_total (clock t) (S u) with hl | hr
    · have := V.mono (mono i hl); rw [readout] at this; change V.cum (a i t) ≤ _ at this; linarith
    · have := V.mono (mono j hr); rw [readout] at this; change _ ≤ V.cum (a j t) at this; linarith
  have diff t i j := (sync t i j).antisymm (sync t j i)
  have gap01 t : V.cum (a 1 t) - V.cum (a 0 t) = 1/3 := by
    have := diff t 1 0; norm_num [b] at this; linarith
  have gap12 t : V.cum (a 2 t) - V.cum (a 1 t) = 1/3 := by
    have := diff t 2 1; norm_num [b] at this; linarith
  have gap20 t : V.cum (a 0 t + 1) - V.cum (a 2 t) = 1/3 := by
    rw [V.turn]; linarith [gap01 t, gap12 t]
  let m : Motion := {
    angle := a
    cont := fun j => (cont j).comp (by dsimp [clock]; fun_prop)
    mono := fun j => (mono j).comp clock_mono
    order := fun t _ => ⟨(V.mono.reflect_lt (by linarith [gap01 t])).le,
      (V.mono.reflect_lt (by linarith [gap12 t])).le,
      (V.mono.reflect_lt (by linarith [gap20 t])).le⟩
    end0 := by rw [finish, start]; norm_num [p, b]
    end1 := by rw [finish, start]; norm_num [p, b]
    end2 := by rw [finish, start]; norm_num [p, b, ← qturn]
    together := by
      intro t ht i j arrived
      apply le_antisymm ((mono j) (clock_mono ht.2))
      have atEnd k : V.cum (a k 1) = 1/3 + b k := by rw [finish]; exact (least _).1
      have eq := diff t j i
      rw [arrived, atEnd] at eq
      change a j 1 ≤ a j t
      rw [finish]; exact (least _).2 (show V.cum (a j t) = 1/3 + b j by linarith) }
  refine ⟨m, fun t _ j => ?_⟩
  fin_cases j
  · exact gap01 t
  · exact gap12 t
  · exact gap20 t

/-- **Stopping positions safe for the second chooser.**
For a triple $v$ of real slice values, a highest-valued slice must remain available after the
first chooser takes any one index. The remaining favorite can depend on that choice; comparison
is against all three slices, including the removed one.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2, p. 203, hints at a tie for greatest value. This predicate describes the
corresponding guarantee after the first choice. -/
def SafeSecond (v : Fin 3 → ℝ) : Prop := ∀ c, ∃ b ≠ c, ∀ j, v j ≤ v b

private theorem cyclic (V : Value) (m : Motion) (j : Fin 3) :
    values V m 1 j = values V m 0 (j + 1) := by
  fin_cases j <;> norm_num [values, m.end0, m.end1, m.end2, V.turn]

private theorem cont_values (V : Value) (m : Motion) (j : Fin 3) :
    Continuous (fun t => values V m t j) := by
  fin_cases j
  · exact (V.cont.comp (m.cont 1)).sub (V.cont.comp (m.cont 0))
  · exact (V.cont.comp (m.cont 2)).sub (V.cont.comp (m.cont 1))
  · exact (V.cont.comp ((m.cont 0).add continuous_const)).sub (V.cont.comp (m.cont 2))

/-- **A first safe stop exists for every legal rotation.**
Suppose a player with a normalized continuous angular valuation will choose second among three
clockwise slices. For any continuous legal rotation whose labeled knives finish at their next
starting positions together, the times in $[0,1]$ at which a global favorite remains after
any first choice have a least member. Thus the player can stop at the first such tie, possibly
at time zero, and choose a slice as valuable as any of the three whatever the first choice.
This stop is no later than any time when a knife has reached its finish.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2 and hint, p. 203, ask for the second player's guarantee and suggest waiting for
a top tie. The existence of the earliest safe time on each legal path is proved here. -/
theorem exists_first_safe_stop (V : Value) (m : Motion) :
    ∃ t, IsLeast {t ∈ Icc (0 : ℝ) 1 | SafeSecond (values V m t)} t ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, m.angle k s = m.angle k 1 → t ≤ s := by
  classical
  suffices ex : ∃ t, IsLeast {s ∈ Icc (0 : ℝ) 1 | SafeSecond (values V m s)} t by
    obtain ⟨t, first⟩ := ex
    refine ⟨t, first, fun s hs k hk => ?_⟩
    rcases le_total t s with h | h
    · exact h
    · have eq j : m.angle j s = m.angle j t := le_antisymm (m.mono j h) (by
        rw [m.together s hs k j hk]; exact m.mono j first.1.1.2)
      apply first.2 ⟨hs, ?_⟩
      simpa only [values, eq] using first.1.2
  let v := values V m
  have hc j : Continuous (fun t => v t j) := cont_values ..
  have closed : IsClosed {t | SafeSecond (v t)} := by
    simp only [SafeSecond, Set.ofPred_forall, Set.ofPred_exists]
    refine isClosed_iInter fun c => isClosed_iUnion_of_finite fun b => ?_
    change IsClosed ({t : ℝ | b ≠ c} ∩ {t | ∀ j, v t j ≤ v t b})
    refine IsClosed.inter ?_ ?_
    · by_cases e : b = c <;> simp [e]
    · rw [Set.ofPred_forall]; exact isClosed_iInter fun j => isClosed_le (hc j) (hc b)
  apply (isCompact_Icc.inter_right closed).exists_isLeast
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (v 0) univ_nonempty
  let s := (Finset.univ : Finset (Fin 3)).erase i
  obtain ⟨k, hk, rot⟩ : ∃ k : Fin 3, k ≠ i ∧ k + 1 = i :=
    (by decide : ∀ i : Fin 3, ∃ k, k ≠ i ∧ k + 1 = i) i
  have sn : s.Nonempty := ⟨k, mem_erase.mpr ⟨hk, mem_univ _⟩⟩
  let alt t := s.sup' sn (v t)
  have ac : Continuous alt := Continuous.finset_sup'_apply _ fun j _ => hc j
  have left : alt 0 ≤ v 0 i := sup'_le _ _ fun j _ => hi j (mem_univ _)
  have right : v 1 i ≤ alt 1 := calc
    _ = v 0 (i + 1) := cyclic ..
    _ ≤ v 0 i := hi _ (mem_univ _)
    _ = v 1 k := by simpa only [rot] using (cyclic V m k).symm
    _ ≤ _ := le_sup' _ (show k ∈ s from mem_erase.mpr ⟨hk, mem_univ _⟩)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (ac.sub (hc i)).continuousOn
    (show (0 : ℝ) ∈ Icc (alt 0 - v 0 i) (alt 1 - v 1 i) from ⟨sub_nonpos.mpr left,
      sub_nonneg.mpr right⟩)
  have eq : alt t = v t i := sub_eq_zero.mp he
  obtain ⟨b, hb, eb⟩ := Finset.exists_mem_eq_sup' sn (v t)
  have maxI j : v t j ≤ v t i := by
    by_cases e : j = i
    · simp [e]
    · exact (le_sup' (v t) (show j ∈ s from mem_erase.mpr ⟨e, mem_univ _⟩)).trans eq.le
  refine ⟨t, ht, fun c => ?_⟩
  by_cases e : i = c
  · exact ⟨b, e ▸ (mem_erase.mp hb).1, fun j => (maxI j).trans (eq.symm.trans eb).le⟩
  · exact ⟨i, e, maxI⟩

/-- **Envy-free play with three rotating knives.**
Let the cutter, second chooser and first chooser have arbitrary normalized, continuous angular
valuations on the same circle. There is a legal equal-value motion for the cutter, safe at
every stop time. There is a first safe time for the second chooser on that motion. At this
time the first chooser can take a favorite slice, the second can take a distinct favorite,
and the remaining index gives the cutter a favorite. Each comparison uses the choosing
player's own measure and includes all three slices. The first chooser can take a favorite
on any legal motion at any play time, not just in the resulting envy-free play.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 11.2, p. 203, asks for individually safe strategies and the resulting envy-free
allocation. The path, earliest safe time and pick witnesses below give a solution here. -/
theorem exists_envyFree_play (A B C : Value) :
    (∀ (m : Motion) s, ∃ c, ∀ j, values C m s j ≤ values C m s c) ∧
    ∃ m : Motion, (∀ s ∈ Icc (0 : ℝ) 1, ∀ j, values A m s j = 1/3) ∧
      ∃ t, IsLeast {s ∈ Icc (0 : ℝ) 1 | SafeSecond (values B m s)} t ∧
        ∃ c b a : Fin 3, b ≠ c ∧ a ≠ b ∧ a ≠ c ∧ ∀ j,
          values C m t j ≤ values C m t c ∧ values B m t j ≤ values B m t b ∧
          values A m t j ≤ values A m t a := by
  have chooseC (m : Motion) s : ∃ c, ∀ j, values C m s j ≤ values C m s c := by
    obtain ⟨c, _, best⟩ := Finset.exists_max_image Finset.univ (values C m s) univ_nonempty
    exact ⟨c, fun j => best j (mem_univ _)⟩
  refine ⟨chooseC, ?_⟩
  obtain ⟨m, thirds⟩ := exists_equal_motion A
  obtain ⟨t, first, _⟩ := exists_first_safe_stop B m
  obtain ⟨c, best⟩ := chooseC m t
  obtain ⟨b, bc, safe⟩ := first.1.2 c
  obtain ⟨a, ab, ac⟩ := (by decide : ∀ b c : Fin 3, ∃ a, a ≠ b ∧ a ≠ c) b c
  exact ⟨m, thirds, t, first, c, b, a, bc, ab, ac, fun j => ⟨best j, safe j,
    (thirds t first.1.1 j).trans_le (thirds t first.1.1 a).symm.le⟩⟩

end MathlibExt.GameTheory.FairDivision.RoundCake
