/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact payoff envelopes for coins biased by their history

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170. Vadhan proves an obstruction for extracting a single unbiased bit
from unpredictable bits. Here the computations depend on the supplied payoff; the full attainable
interval and the path relabeling theorem are derived rather than attributed to the proposition.

Remarks not stated by any declaration here: in `endpoint_perm` the multiset of leaf masses is
that of independent bits of bias $d$, but the law of the output word need not be a product law
in its original labeling. The joint optimum in `concentration` need not maximize the probability
of a prescribed event, since the maximizing event can depend on how leaves are labeled.
-/

@[expose] public section
namespace ProbabilityTheory.CausalBiasEnvelope
open Finset

/-- **Conditional probability policy.** A real-valued transition assignment: a real number
for each finite Boolean history, written in chronological order, read as the weight of a true
next bit. The type allows any real values; the theorems assume `p h ∈ Icc d (1-d)` at every
history `h`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, uses unpredictable-bit sources. This representation assigns
transitions even at unused histories. -/
abbrev Policy := List Bool → ℝ

/-- **Policy after one specified answer.** Prefix that Boolean value to any remaining history
before asking the original policy for its next probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, constrains conditional bit biases. This notation for finite
payoff trees is used here. -/
def child (p : Policy) (b : Bool) : Policy := fun h ↦ p (b :: h)
private def glue (r : ℝ) (s : Bool → Policy) : Policy
  | [] => r
  | b :: h => s b h
/-- **Leaf words.** For $n$ binary steps a leaf is a word indexed by the first $n$ positions.
There is one leaf at depth zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, constrains conditional bit biases. This notation for finite
payoff trees is used here. -/
abbrev W (n : ℕ) := Fin n → Bool
/-- **Score on one child.** At a positive depth, fix the first Boolean value and apply the
original real score to that bit followed by the remaining word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, constrains conditional bit biases. This notation for finite
payoff trees is used here. -/
def part {n : ℕ} (f : W (n + 1) → ℝ) (b : Bool) := fun x : W n ↦ f (Fin.cons b x)
/-- **Weighted branch score.** With next-bit probability $r$, weight the false score by
$1-r$ and the true score by $r$. The expression is defined for all real arguments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, constrains conditional bit biases. This notation for finite
payoff trees is used here. -/
def blend (r a b : ℝ) := (1-r)*a+r*b

/-- **Recursive weighted average of a terminal payoff.** For a real-valued score $f$ on
length-$n$ Boolean words, at length zero evaluate the score at the empty word; at length $n+1$
take $(1-r)$ times the value of the false continuation plus $r$ times the value of the true
continuation, where $r$ is the policy's value at the empty history. This is an expectation
when every value of the policy lies in $[0,1]$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, studies the output bit of a fixed extractor. Real scores and
their recursive expectations are used here. -/
noncomputable def value (p : Policy) : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0,f => f Fin.elim0
  | n+1,f => (1-p [])*value (child p false) n (part f false) +
      p []*value (child p true) n (part f true)

/-- **Upper payoff by backward induction.** At a fork, maximize its affine combination
by comparing the two endpoint probabilities $d,1 - d$, having first optimized both continuations.
The two endpoints can be chosen differently after different histories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, gives an obstruction to deterministic bit extraction. This
payoff-dependent optimization is defined here. -/
noncomputable def upper (d : ℝ) : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0,f => f Fin.elim0
  | n+1,f => let a := upper d n (part f false); let b := upper d n (part f true)
              max (blend d a b) (blend (1 - d) a b)

private lemma affine_upper {d r a b : ℝ} (h : d ≤ r ∧ r ≤ 1 - d) :
    blend r a b ≤ max (blend d a b) (blend (1 - d) a b) := by
  rcases le_total a b with H | H
  · apply le_max_of_le_right; dsimp [blend]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr H)]
  · apply le_max_of_le_left; dsimp [blend]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr H)]

private lemma bound {d : ℝ} (hd : 0 ≤ d) (p : Policy) (hp : ∀ h, p h ∈ Set.Icc d (1 - d))
    (n : ℕ) (f : W n → ℝ) : value p n f ≤ upper d n f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have H (b : Bool) := ih (child p b) (fun h ↦ hp (b::h)) (part f b)
    let a := upper d n (part f false); let b := upper d n (part f true)
    have rr := hp []; have hr : 0 ≤ p [] := hd.trans rr.1
    have hs : 0 ≤ 1 - p [] := by linarith [rr.2]
    exact (add_le_add (mul_le_mul_of_nonneg_left (H false) hs)
      (mul_le_mul_of_nonneg_left (H true) hr)).trans
      (affine_upper (a := a) (b := b) rr)

private lemma attain (d : ℝ) (n : ℕ) (f : W n → ℝ) : ∃ p : Policy,
    (∀ h, p h = d ∨ p h = 1 - d) ∧ value p n f = upper d n f := by
  induction n with
  | zero => exact ⟨fun _ ↦ d,fun _ ↦ Or.inl rfl,rfl⟩
  | succ n ih =>
    choose S endp eq using fun b ↦ ih (part f b)
    let a := upper d n (part f false); let b := upper d n (part f true)
    let r := if blend d a b ≤ blend (1 - d) a b then 1 - d else d
    refine ⟨glue r S,?_,?_⟩
    · intro h; cases h with
      | nil => dsimp [glue,r]; split_ifs <;> simp
      | cons x xs => exact endp x xs
    · change blend r (value (S false) n (part f false)) (value (S true) n (part f true)) =
        max (blend d a b) (blend (1 - d) a b)
      rw [eq,eq]; dsimp only [r]; split_ifs with H
      · exact (max_eq_right H).symm
      · exact (max_eq_left (le_of_not_ge H)).symm

private lemma valid_of_end {d : ℝ} (h : d ≤ 1 - d) {p : Policy} (hp : ∀ s, p s = d ∨ p s = 1 - d) :
    ∀ s, p s ∈ Set.Icc d (1 - d) := by
  intro s; rcases hp s with eq | eq <;> rw [eq]
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

private lemma neg_value (p : Policy) (n : ℕ) (f : W n → ℝ) :
    value p n (fun x ↦ -f x) = -value p n f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [value]; change (1-p [])*value _ n (fun x ↦ -part f false x) +
      p []*value _ n (fun x ↦ -part f true x) = _
    rw [ih,ih]; ring

private lemma varies (n : ℕ) (f : W n → ℝ) (p q : Policy) :
    Continuous (fun t : ℝ ↦ value (fun s ↦ (1-t)*p s+t*q s) n f) := by
  induction n generalizing p q with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun t : ℝ ↦ (1-((1-t)*p []+t*q []))*
        value (fun s ↦ (1-t)*child p false s+t*child q false s) n (part f false) +
      ((1-t)*p []+t*q [])*value (fun s ↦ (1-t)*child p true s+t*child q true s) n (part f true))
    apply Continuous.add <;> apply Continuous.mul
    · fun_prop
    · apply ih
    · fun_prop
    · apply ih

/-- **All attainable values form the full closed Bellman interval.** Fix $0\le d\le1/2$ and
a real score $f$ on length-$n$ bit words. The set of values `value p n f` over policies $p$ with
$p(s)\in[d,1-d]$ at every history $s$ is exactly the closed interval from minus the upper
envelope for the negated score to the upper envelope for $f$. The result also covers
zero-length words and $d = 1/2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, proves an existential bias obstruction for a single output bit.
The exact interval for each specified real score is proved here. -/
theorem interval {d : ℝ} (hd : 0 ≤ d) (hhalf : d ≤ 1 / 2) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    {v | ∃ p : Policy, (∀ s, p s ∈ Set.Icc d (1 - d)) ∧ value p n f = v} =
      Set.Icc (-upper d n (fun x ↦ -f x)) (upper d n f) := by
  ext v; constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨by linarith [bound hd p hp n (fun x ↦ -f x),neg_value p n f],bound hd p hp n f⟩
  · intro hv; obtain ⟨p,hp,P⟩ := attain d n (fun x ↦ -f x); obtain ⟨q,hq,Q⟩ := attain d n f
    rw [neg_value] at P
    let mix (t : ℝ) : Policy := fun s ↦ (1-t)*p s+t*q s
    let g (t : ℝ) := value (mix t) n f
    have z : g 0 = -upper d n (fun x ↦ -f x) := by simpa [g,mix] using congrArg Neg.neg P
    have o : g 1 = upper d n f := by simpa [g,mix] using Q
    have inRange : v ∈ Set.Icc (g 0) (g 1) := by rwa [z,o]
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (varies n f p q).continuousOn inRange
    refine ⟨mix t,fun s ↦ ?_,e⟩
    have pp := valid_of_end (by linarith : d ≤ 1 - d) hp s
    have qq := valid_of_end (by linarith : d ≤ 1 - d) hq s
    exact (convex_Icc d (1 - d) : Convex ℝ (Set.Icc d (1 - d))) pp qq
      (sub_nonneg.mpr ht.2) ht.1 (by ring)


/-- **Mass of a complete path.** Multiply the successive transition probabilities, using the
entire prefix as the policy history: a true bit contributes the policy's value $r$ at its
prefix and a false bit contributes $1-r$. The empty path has mass one. When every value of the
policy lies in $[0,1]$, `normalized` proves that these masses are nonnegative and sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, constrains the next bit after a prefix. This finite path
representation and the computations with its masses are supplied here. -/
noncomputable def mass (p : Policy) : (n : ℕ) → W n → ℝ
  | 0,_ => 1
  | n+1,x => (if x 0 then p [] else 1-p []) * mass (child p (x 0)) n (Fin.tail x)

/-- **Backward evaluation as a sum over leaves.** For an arbitrary policy and a real score on
all $n$-bit words, backward evaluation equals the sum of payoff times path mass over the leaves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, treats the probability of an output event. This identity for the
entire payoff functional is proved here. -/
theorem expectation (p : Policy) (n : ℕ) (f : W n → ℝ) :
    value p n f = ∑ x, mass p n x * f x := by
  induction n generalizing p with
  | zero =>
    rw [Fintype.sum_subsingleton _ Fin.elim0]; simp [value,mass]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
    rw [← e.sum_comp (fun x ↦ mass p (n+1) x * f x),Fintype.sum_prod_type,Fintype.sum_bool]
    change (1-p [])*value _ n (part f false) + p []*value _ n (part f true) = _
    rw [ih,ih,mul_sum,mul_sum,add_comm]; apply congrArg₂ (·+·) <;>
      apply sum_congr rfl <;> intro x _ <;> simp [e,part,mass,Fin.consEquiv] <;> ring

/-- **Normalization and nonnegativity.** On $n$-bit words a policy with all transition
probabilities between zero and one induces nonnegative masses summing to one. At length zero
this is the unit mass on the empty word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 170, works with a joint source. The normalization of these explicitly generated masses
is checked here. -/
theorem normalized (p : Policy) (hp : ∀ h, p h ∈ Set.Icc 0 1) (n : ℕ) :
    (∀ x, 0 ≤ mass p n x) ∧ ∑ x, mass p n x = 1 := by
  constructor
  · induction n generalizing p with
    | zero => intro x; exact zero_le_one
    | succ n ih =>
      intro x; apply mul_nonneg
      · split_ifs
        · exact (hp []).1
        · exact sub_nonneg.mpr (hp []).2
      · exact ih _ (fun h ↦ hp (x 0::h)) _
  · have H (q : Policy) (k : ℕ) : value q k (fun _ ↦ 1) = 1 := by
      induction k generalizing q with
      | zero => rfl
      | succ k ih =>
        change (1-q [])*value _ k (fun _ ↦ 1) + q []*value _ k (fun _ ↦ 1) = 1
        rw [ih,ih]; ring
    simpa using (expectation p n fun _ ↦ 1).symm.trans (H p n)

private def flip (b : Bool) : Bool ≃ Bool :=
  if b then Equiv.refl Bool else ⟨not,not,Bool.not_not,Bool.not_not⟩

/-- **Endpoint policies permute the iid path masses.** If every conditional probability is
either $d$ or $1 - d$ (for any real $d$), there is a bijection on length-$n$ words carrying
this policy's mass at each word to the mass of its image under the constant policy $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, concerns unpredictable-bit sources. This path-bijection property
is a separate result about endpoint-valued transitions. -/
theorem endpoint_perm (d : ℝ) (n : ℕ) (p : Policy) (hp : ∀ s, p s = d ∨ p s = 1 - d) :
    ∃ e : Equiv.Perm (W n), ∀ x, mass p n x = mass (fun _ ↦ d) n (e x) := by
  induction n generalizing p with
  | zero => exact ⟨Equiv.refl _,fun _ ↦ rfl⟩
  | succ n ih =>
    classical
    choose es eq using fun b ↦ ih (child p b) (fun h ↦ hp (b::h))
    let e := flip (decide (p [] = d))
    let v : Equiv.Perm (Bool × W n) :=
      ⟨fun (b,x) ↦ (e b,es b x),fun (c,y) ↦ (e.symm c,(es (e.symm c)).symm y),
        by intro ⟨b,x⟩; simp,by intro ⟨c,y⟩; simp⟩
    let C := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
    refine ⟨C.symm.trans (v.trans C),fun x ↦ ?_⟩
    obtain ⟨⟨b,y⟩,rfl⟩ := C.surjective x
    have H (b : Bool) : (if b then p [] else 1-p []) = (if e b then d else 1 - d) := by
      by_cases h : p [] = d
      · simp [e,flip,h]
      · have hh := (hp []).resolve_left h
        have hd : 1 - d ≠ d := hh ▸ h
        cases b <;> simp [e,flip,hh,hd]
    have ec (b : Bool) : child (fun _ ↦ d) b = fun _ ↦ d := rfl
    simpa [C,v,mass,Fin.consEquiv,ec] using congrArg₂ (·*·) (H b) (eq b y)

/-- **The largest mass carried by a set of a fixed size.** Let $0\le d\le1/2$ and $k\le2^n$.
There is a set $T$ of $k$ length-$n$ words such that $d\in[d,1-d]$ (so the constant policy
$d$ is admissible), and for every policy $p$ with $p(h)\in[d,1-d]$ at every history $h$ and every
set $S$ of $k$ words, the sum of the masses of $S$ under $p$ is at most the sum of the masses
of $T$ under the constant policy $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, addresses a fixed bit extractor. The extremum over event sizes
and the iid comparison are proved here. -/
theorem concentration {d : ℝ} (hd : 0 ≤ d) (hhalf : d ≤ 1 / 2) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    ∃ T : Finset (W n), T.card = k ∧ d ∈ Set.Icc d (1 - d) ∧
    ∀ p : Policy, (∀ h, p h ∈ Set.Icc d (1 - d)) →
      ∀ S : Finset (W n), S.card = k → ∑ x ∈ S, mass p n x ≤ ∑ x ∈ T, mass (fun _ ↦ d) n x := by
  classical
  have hsize : k ≤ (univ : Finset (W n)).card := by simpa [W,Fintype.card_fun] using hk
  obtain ⟨T,ht,top⟩ := (univ.powersetCard k : Finset (Finset (W n))).exists_max_image
    (fun S ↦ ∑ x ∈ S, mass (fun _ ↦ d) n x) (powersetCard_nonempty.mpr hsize)
  refine ⟨T,(mem_powersetCard.mp ht).2,⟨le_rfl,by linarith⟩,fun p hp S hs ↦ ?_⟩
  let f (x : W n) : ℝ := if x ∈ S then 1 else 0
  have val (q : Policy) : value q n f = ∑ x ∈ S, mass q n x := by
    rw [expectation]; simp [f,mul_ite]
  obtain ⟨q,ep,E⟩ := attain d n f
  have B := bound hd p hp n f; rw [← E,val,val] at B
  obtain ⟨e,perm⟩ := endpoint_perm d n q ep
  have H := top (S.image e) (mem_powersetCard.mpr
    ⟨subset_univ _,by rwa [card_image_of_injective _ e.injective]⟩)
  apply B.trans; rw [sum_image e.injective.injOn] at H; simpa only [perm] using H

end ProbabilityTheory.CausalBiasEnvelope
