/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.InformationTheory.Pinsker
public import MathlibExt.InformationTheory.MutualInformation

open scoped BigOperators
open MathlibExt.InformationTheory.Pinsker (csiszar_kullback_pinsker_of_support)

namespace InformationTheory.WalkDoubling

-- State i encodes the position 2i-n after n fair signs. The number of
-- paths ending there is choose(n,i).
private abbrev Site (n : ℕ) := Fin (n+1)

private def position (n : ℕ) (i : Site n) : ℤ := 2 * (i.val : ℤ) - n

private noncomputable def mass (n : ℕ) (i : Site n) : ℝ := (n.choose i.val : ℝ) / 2^n

private lemma mass_nn (n : ℕ) (i : Site n) : 0 ≤ mass n i := by
  unfold mass
  positivity

private lemma mass_sum (n : ℕ) : ∑ i, mass n i = 1 := by
  classical
  have h : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  simp only [mass, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ)) (n+1), h]
  exact div_self (by positivity)

private lemma choose_half (m k : ℕ) : (m+1).choose k ≤ 2^m := by
  induction m generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k =>
          cases k with
          | zero => decide
          | succ k => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ m ih =>
      cases k with
      | zero => simp only [Nat.choose_zero_right]; exact Nat.one_le_two_pow
      | succ k =>
          rw [Nat.choose_succ_succ]
          rw [pow_succ 2 m]
          have h₁ := ih k
          have h₂ := ih k.succ
          exact (Nat.add_le_add h₁ h₂).trans_eq (by omega)

private lemma mass_half {n : ℕ} (hn : 0 < n) (i : Site n) :
    mass n i ≤ 1/2 := by
  cases n with
  | zero => omega
  | succ m =>
      have h : (((m+1).choose i.val : ℕ) : ℝ) ≤ (2:ℝ)^m := by
        exact_mod_cast choose_half m i.val
      unfold mass
      apply (div_le_iff₀ (by positivity)).2
      rw [pow_succ]
      linarith

private noncomputable def E (n : ℕ) (f : Site n → ℝ) := ∑ i, mass n i * f i

private noncomputable def E₂ (n : ℕ) (f : Site n → Site n → ℝ) :=
  E n fun i => E n (f i)

private lemma E_const (n : ℕ) (c : ℝ) : E n (fun _ => c) = c := by
  unfold E
  rw [← Finset.sum_mul, mass_sum, one_mul]

private lemma E_scale (n : ℕ) (c : ℝ) (f : Site n → ℝ) :
    E n (fun i => c * f i) = c * E n f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma E_add (n : ℕ) (f g : Site n → ℝ) :
    E n (fun i => f i + g i) = E n f + E n g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

private lemma E_sub (n : ℕ) (f g : Site n → ℝ) :
    E n (fun i => f i - g i) = E n f - E n g := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

private lemma E₂_prod (n : ℕ) (f g : Site n → ℝ) :
    E₂ n (fun i j => f i * g j) = E n f * E n g := by
  simp only [E₂, E_scale]
  unfold E
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma E₂_swap (n : ℕ) (f : Site n → Site n → ℝ) :
    E₂ n (fun i j => f j i) = E₂ n f := by
  unfold E₂ E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def sg (x : ℤ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
private def atZero (x : ℤ) : ℝ := if x = 0 then 1 else 0

private lemma sg_neg (x : ℤ) : sg (-x) = -sg x := by
  unfold sg
  split_ifs <;> norm_num <;> omega

private lemma abs_sg_le (x : ℤ) : |sg x| ≤ 1 := by
  unfold sg
  split_ifs <;> norm_num

private lemma sign_identity (x y : ℤ) :
    (sg x + sg y) * sg (x+y) =
      1 - atZero x * atZero y + sg x * sg y := by
  unfold sg atZero
  split_ifs <;> norm_num <;> omega

private lemma E_sign (n : ℕ) : E n (fun i => sg (position n i)) = 0 := by
  classical
  have hv (i : Site n) : (Fin.revPerm i).val = n - i.val := by
    simp [Fin.revPerm_apply, Fin.val_rev]
  have hm (i : Site n) : mass n (Fin.revPerm i) = mass n i := by
    simp only [mass, hv, Nat.choose_symm (Nat.le_of_lt_succ i.isLt)]
  have hx (i : Site n) : position n (Fin.revPerm i) = -position n i := by
    unfold position
    rw [hv]
    have hi := i.isLt
    omega
  let f : Site n → ℝ := fun i => mass n i * sg (position n i)
  have hr : (∑ i, f i) = ∑ i, -f i := by
    calc
      _ = ∑ i, f (Fin.revPerm i) := (Equiv.sum_comp Fin.revPerm f).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by simp only [f,hm,hx,sg_neg,mul_neg]
  rw [Finset.sum_neg_distrib] at hr
  change (∑ i, f i) = 0
  linarith

private lemma zero_mass_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ E n (fun i => atZero (position n i)) ∧
      E n (fun i => atZero (position n i)) ≤ 1/2 := by
  classical
  let k : Site n := ⟨n/2, by omega⟩
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mass_nn n i) (by
      change 0 ≤ if position n i = 0 then (1:ℝ) else 0
      split <;> norm_num)
  · calc
      _ ≤ ∑ i : Site n, if i = k then (1/2 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hz : position n i = 0
        · have hik : i = k := by
            apply Fin.ext
            change i.val = n/2
            unfold position at hz
            omega
          subst i;simpa only [atZero,ite_eq_left hz,mul_one,ite_true] using mass_half hn k
        · simp [atZero, hz]
          split_ifs <;> norm_num
      _ = _ := by simp

private lemma sign_signal {n : ℕ} (hn : 0 < n) :
    3/8 ≤ E₂ n (fun i j => sg (position n i) *
      sg (position n i + position n j)) := by
  let s : Site n → ℝ := fun i => sg (position n i)
  let z : Site n → ℝ := fun i => atZero (position n i)
  let F : Site n → Site n → ℝ := fun i j =>
    s i * sg (position n i + position n j)
  have hpt (i j : Site n) :
      F i j + F j i = 1 - z i * z j + s i * s j := by
    dsimp only [F, s, z]
    rw [add_comm (position n j) (position n i), ← add_mul, sign_identity]
  have h :
      E₂ n F + E₂ n F = 1 - E n z * E n z + E n s * E n s := by
    calc
      _ = E₂ n (fun i j => F i j + F j i) := by
        have hadd : E₂ n (fun i j => F i j + F j i) =
            E₂ n F + E₂ n (fun i j => F j i) := by
          simp only [E₂, E_add]
        rw [hadd, E₂_swap]
      _ = E₂ n (fun i j => 1 - z i * z j + s i * s j) := by
        congr 1
        funext i j
        exact hpt i j
      _ = _ := by
        have hlin :
            E₂ n (fun i j => 1 - z i * z j + s i * s j) =
              E₂ n (fun _ _ => 1) - E₂ n (fun i j => z i * z j) +
              E₂ n (fun i j => s i * s j) := by
          simp only [E₂, E_add, E_sub]
        rw [hlin, E₂_prod, E₂_prod]
        simp only [E₂, E_const]
  have hs : E n s = 0 := E_sign n
  have hz := zero_mass_bounds hn
  have hz2 : E n z * E n z ≤ (1/2:ℝ)*(1/2) :=
    mul_self_le_mul_self hz.1 hz.2
  change 3/8 ≤ E₂ n F
  rw [hs] at h
  linarith only [h, hz2]

-- Two consecutive independent n-step blocks have up-step counts i,j.
-- The observed count pair is (i,i+j), not (i,j).
private def join {n : ℕ} (i j : Site n) : Site (2 * n) :=
  ⟨i.val+j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

private lemma position_join {n : ℕ} (i j : Site n) :
    position (2*n) (join i j) = position n i + position n j := by
  dsimp [position, join]
  ring

private noncomputable def row {n : ℕ} (i : Site n) (k : Site (2 * n)) : ℝ :=
  ∑ j : Site n, if join i j = k then mass n j else 0

private lemma row_eval {n : ℕ} (i : Site n) (g : Site (2 * n) → ℝ) :
    ∑ k, row i k * g k = E n (fun j => g (join i j)) := by
  classical
  unfold row E
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul]

private noncomputable def joint (n : ℕ) (t : Site n × Site (2 * n)) : ℝ :=
  mass n t.1 * row t.1 t.2

private noncomputable def col (n : ℕ) (k : Site (2 * n)) : ℝ :=
  ∑ i, joint n (i,k)

private noncomputable def independent (n : ℕ) (t : Site n × Site (2 * n)) : ℝ :=
  mass n t.1 * col n t.2

private lemma joint_eval (n : ℕ) (g : Site n × Site (2 * n) → ℝ) :
    (∑ t, joint n t * g t) = E₂ n (fun i j => g (i, join i j)) := by
  rw [Fintype.sum_prod_type]
  unfold E₂
  change (∑ i, ∑ k, (mass n i * row i k) * g (i,k)) =
    ∑ i, mass n i * E n (fun j => g (i, join i j))
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, row_eval]

private lemma joint_nn (n : ℕ) (t : Site n × Site (2 * n)) : 0 ≤ joint n t :=
  mul_nonneg (mass_nn _ _) (Finset.sum_nonneg fun j _ => by
    split_ifs <;> first | exact mass_nn _ _ | exact le_rfl)

private lemma joint_sum (n : ℕ) : ∑ t, joint n t = 1 := by
  simpa only [mul_one, E₂, E_const] using joint_eval n (fun _ => 1)

private lemma col_sum (n : ℕ) : ∑ k, col n k = 1 := by
  unfold col
  rw [Finset.sum_comm, ← Fintype.sum_prod_type, joint_sum]

private lemma ind_sum (n : ℕ) : ∑ t, independent n t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [independent, ← Finset.mul_sum, col_sum, mul_one, mass_sum]

private lemma ac (n : ℕ) (t : Site n × Site (2 * n)) :
    independent n t = 0 → joint n t = 0 := by
  rintro h
  rcases mul_eq_zero.mp h with hm | hc
  · simp [joint, hm]
  · have hle : joint n t ≤ col n t.2 := by
      exact Finset.single_le_sum (f := fun i => joint n (i,t.2))
        (fun i _ => joint_nn n _) (Finset.mem_univ t.1)
    exact le_antisymm (hc ▸ hle) (joint_nn n t)

private noncomputable def testScore (n : ℕ) (t : Site n × Site (2 * n)) : ℝ :=
  sg (position n t.1) * sg (position (2*n) t.2)

private lemma test_bound (n : ℕ) (t : Site n × Site (2 * n)) :
    |testScore n t| ≤ 1 := by
  rw [testScore, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sg_le _) (abs_nonneg _)).trans (by simpa using abs_sg_le _)

private lemma null_score (n : ℕ) :
    ∑ t, independent n t * testScore n t = 0 := by
  rw [Fintype.sum_prod_type]
  let c := ∑ k : Site (2 * n), col n k * sg (position (2*n) k)
  calc
    _ = ∑ i : Site n, (mass n i * sg (position n i)) * c := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [c]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        unfold independent testScore
        ring
    _ = 0 := by
      rw [← Finset.sum_mul]
      change E n (fun i => sg (position n i)) * c = 0
      rw [E_sign, zero_mul]

private theorem bound (n : ℕ) (hn : 0 < n) :
    (9/128 : ℝ) ≤ ∑ t, joint n t * Real.log (joint n t / independent n t) := by
  classical
  have hj : 3/8 ≤ ∑ t, joint n t * testScore n t := by
    rw [joint_eval]
    simpa only [testScore, position_join] using sign_signal hn
  have htest (t : Site n × Site (2 * n)) :
      (joint n t - independent n t) * testScore n t ≤
        |joint n t - independent n t| := by
    calc
      _ ≤ |(joint n t - independent n t) * testScore n t| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (test_bound n t)
  have hL := Finset.sum_le_sum (s := Finset.univ) (fun t _ => htest t)
  simp only [sub_mul, Finset.sum_sub_distrib, null_score, sub_zero] at hL
  have hlow : (3/8 : ℝ) ≤ ∑ t, |joint n t - independent n t| := hj.trans hL
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/8) hlow
  have hp := csiszar_kullback_pinsker_of_support (joint n) (independent n)
    (joint_nn n) (fun t => mul_nonneg (mass_nn n _)
      (Finset.sum_nonneg fun i _ => joint_nn n (i,t.2)))
    (joint_sum n) (ind_sum n) (ac n)
  nlinarith only [hsq, hp]

-- The public joint law, written with binomial coefficients, agrees with `joint`.
private lemma walk_formula (n : ℕ) (t : Fin (n + 1) × Fin (2 * n + 1)) :
    (n.choose t.1.val : ℝ) / 2^n *
      (∑ j : Fin (n + 1), if t.1.val + j.val = t.2.val then (n.choose j.val : ℝ) / 2^n else 0) =
      joint n t := by
  dsimp only [joint, row]; congr 1; apply Finset.sum_congr rfl; intro j _
  simp only [join, Fin.ext_iff, mass]

/-- **Joint law of a fair binary walk at times $n$ and $2n$.** Label the position of a walk
with independent fair $\pm1$ steps by its number of positive steps. This is the probability
mass function on pairs $(i,k)$ with $0\le i\le n$ and $0\le k\le 2n$ that gives $(i,k)$ the
mass $\binom{n}{i}2^{-n}\binom{n}{k-i}2^{-n}$ when $i\le k\le i+n$ and zero otherwise: the
joint law of a binomial count $i$ with parameters $n$ and $1/2$ and of its sum $k=i+j$ with an
independent count $j$ of the same law, that is, of the counts after $n$ and $2n$ steps.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.33(a), p. 181, concerns the positions of a symmetric
random walk at times $n$ and $2n$. Its description as a mass function on counts is given here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public noncomputable def walkJoint (n : ℕ) : PMF (Fin (n + 1) × Fin (2 * n + 1)) :=
  PMF.ofFintype (fun t => ENNReal.ofReal ((n.choose t.1.val : ℝ) / 2^n *
      ∑ j : Fin (n + 1), if t.1.val + j.val = t.2.val then (n.choose j.val : ℝ) / 2^n else 0))
    (by
      simp only [walk_formula]
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => joint_nn n t, joint_sum, ENNReal.ofReal_one])

/-- The mass of `walkJoint n` at a pair of counts, as a real number. -/
public theorem walkJoint_apply (n : ℕ) (t : Fin (n + 1) × Fin (2 * n + 1)) :
    (walkJoint n t).toReal = (n.choose t.1.val : ℝ) / 2^n *
      ∑ j : Fin (n + 1), if t.1.val + j.val = t.2.val then (n.choose j.val : ℝ) / 2^n else 0 := by
  rw [walkJoint, PMF.ofFintype_apply, walk_formula, ENNReal.toReal_ofReal (joint_nn n t)]

/-- **Doubling the elapsed time of a fair binary walk leaves uniformly positive information.**
For each integer $n>0$, the mutual information in nats (`mutualInfo`) of the joint law
`walkJoint n` of the numbers of positive steps of a fair binary walk at times $n$ and $2n$ is
at least $9/128$. The bound applies also when the earlier position has positive mass at zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.33(a), p. 181, asks whether the limit inferior of the
mutual information is positive. The explicit finite-time inequality from a bounded sign
test is proved here, not the exact limiting value asked for in part (b).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem walk_doubling_information (n : ℕ) (hn : 0 < n) :
    (9/128 : ℝ) ≤ mutualInfo (walkJoint n) := by
  have e (t : Fin (n + 1) × Fin (2 * n + 1)) : (walkJoint n t).toReal = joint n t := by
    rw [walkJoint_apply, walk_formula]
  have first (i : Site n) : ∑ k, joint n (i, k) = mass n i := by
    simpa only [joint, ← Finset.mul_sum, mul_one, E_const] using
      congrArg (mass n i * ·) (row_eval i (fun _ => 1))
  rw [mutualInfo_eq_sum]
  simp only [e, first]
  have hb := bound n hn
  simp only [Fintype.sum_prod_type, independent, col] at hb
  exact hb

end InformationTheory.WalkDoubling
