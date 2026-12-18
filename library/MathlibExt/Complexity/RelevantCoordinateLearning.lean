/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Seed trees for a recursive search.** At depth zero a seed is a Boolean cube input. At
successor depth it consists of one finder seed and two child seed trees.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Lemma 6.37, p. 156, reduces learning a junta to finding a relevant
coordinate; Exercise 6.31, pp. 167–168, asks for a proof. The finite product of seeds at the
nodes and leaves is defined here. -/
abbrev SearchCoins (I : Type) (n : ℕ) : ℕ → Type
  | 0 => BoolCube n
  | k+1 => I × SearchCoins I n k × SearchCoins I n k

instance {I : Type} [Fintype I] {n : ℕ} (k : ℕ) : Fintype (SearchCoins I n k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (BoolCube n))
  | succ k h => exact @instFintypeProd _ _ inferInstance (@instFintypeProd _ _ h h)
instance {I : Type} [Nonempty I] {n : ℕ} (k : ℕ) : Nonempty (SearchCoins I n k) := by
  induction k with
  | zero => exact ⟨fun _ => false⟩
  | succ k h => exact ⟨Classical.choice ‹Nonempty I›,Classical.choice h,Classical.choice h⟩

/-- **Learner driven by a relevant-coordinate finder.** For a Boolean target $f$ on $n$ bits, the
finder uses the current node's seed to select a coordinate. For each prediction, recurse on the
target restricted to the matching bit, using that child's seed tree. At depth zero use one labeled
example as a constant prediction. The complete splitting tree with depth budget $k$ has $2^k-1$
internal nodes and $2^k$ leaves. A finder may return any coordinate on a constant target.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Lemma 6.37, p. 156, states a learning reduction; Exercise 6.31, pp. 167–168,
asks for its proof. The particular recursive predictor and its finite seed tree are defined
here. -/
def learnBySplitting {I : Type} {n : ℕ}
    (find : (BoolCube n → Bool) → I → Fin n) : (k : ℕ) → (BoolCube n → Bool) →
      SearchCoins I n k → BoolCube n → Bool
  | 0,f,c,_ => f c
  | k+1,f,c,x =>
    let i := find f c.1
    if x i then learnBySplitting find k (fun y => f (Function.update y i true)) c.2.1 x
    else learnBySplitting find k (fun y => f (Function.update y i false)) c.2.2 x

private lemma on_constant {I : Type} {n} (find : (BoolCube n → Bool) → I → Fin n)
    (b : Bool) (k) (c : SearchCoins I n k) :
    learnBySplitting find k (fun _ => b) c = fun _ => b := by
  induction k with
  | zero => rfl
  | succ k ih => funext x; simp only [learnBySplitting,ih]; split <;> rfl

private lemma avg_split {I : Type} [Fintype I] {k n} (g : SearchCoins I n (k + 1) → ℝ) :
    (𝔼 c, g c) = 𝔼 r, 𝔼 u, 𝔼 v, g (r,u,v) := by
  change (𝔼 c : I × SearchCoins I n k × SearchCoins I n k, g c) = _
  rw [← univ_product_univ,expect_product]; apply expect_congr rfl; intro r _
  rw [← univ_product_univ,expect_product]

open scoped Classical in
/-- **Exact junta learning from single-coordinate discovery.** A Boolean function is a
$k$-junta if some set of at most $k$ positions determines every output. A coordinate is
relevant if two inputs differing only there can have different outputs. Suppose a randomized
finder on every nonconstant such target returns a relevant coordinate, with error at most
$\delta\ge0$ on a uniform, nonempty finite seed space. Recursive
splitting with fresh independent seeds and one uniform labeled example at each depth-zero
leaf produces the entire truth table correctly except with probability at most
$(2^k-1)\delta$. Correctness means agreement everywhere, not just on a fresh example.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Lemma 6.37, p. 156, states a runtime reduction using a high-confidence
relevant-coordinate finder. Exercise 6.31, pp. 167–168, asks for a proof. The finite
uniform-seed success bound for this recursive procedure is proved here. -/
theorem relevant_coordinate_learning {I : Type} [Fintype I] [Nonempty I] {n k : ℕ}
    (find : (BoolCube n → Bool) → I → Fin n) {δ : ℝ} (nn : 0 ≤ δ) :
    let depends := fun (f : BoolCube n → Bool) (J : Finset (Fin n)) =>
      ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y
    let ok := fun (f : BoolCube n → Bool) (r : I) =>
      (∃ b, f = fun _ => b) ∨ ∃ x, f x ≠ f (Function.update x (find f r) (!(x (find f r))))
    (∀ f J, J.card ≤ k → depends f J → (𝔼 r, if ¬ok f r then (1:ℝ) else 0) ≤ δ) →
    ∀ f J, J.card ≤ k → depends f J →
      (𝔼 c, if learnBySplitting find k f c ≠ f then (1:ℝ) else 0) ≤ (2^k-1)*δ := by
  classical
  intro depends ok oracle
  let bad (d) (f : BoolCube n → Bool) (c : SearchCoins I n d) : ℝ :=
    if learnBySplitting find d f c ≠ f then 1 else 0
  have go (d) (dk : d ≤ k) (f J) (size : J.card ≤ d) (h : depends f J) :
      (𝔼 c, bad d f c) ≤ (2^d-1)*δ := by
    induction d generalizing f J with
    | zero =>
      have empty : J = ∅ := card_eq_zero.mp (by omega)
      have eq (c : SearchCoins I n 0) : learnBySplitting find 0 f c = f := by
        funext x; exact h c x (by simp [empty])
      simp [bad,eq]
    | succ d ih =>
      have p := oracle f J (size.trans dk) h
      let M : ℝ := (2^d-1)*δ
      have nonneg : 0 ≤ M := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) nn
      have point (r : I) : (𝔼 u, 𝔼 v, bad (d+1) f (r,u,v)) ≤
          (if ¬ok f r then 1 else 0) + 2*M := by
        by_cases good : ok f r
        · simp only [good,not_true_eq_false,ite_false,zero_add]
          rcases good with ⟨b,rfl⟩|⟨x,hx⟩
          · have e u v := on_constant find b (d+1) ((r,u,v) : SearchCoins I n (d+1))
            simp only [bad,e,ne_eq,eq_self,not_true_eq_false,ite_false,Fintype.expect_const]
            linarith
          · let i := find f r
            have mem : i ∈ J := by
              by_contra ne; apply hx; apply h; intro j hj
              exact (Function.update_of_ne (show j ≠ i from fun e => ne (e ▸ hj)) ..).symm
            let side (b : Bool) (y : BoolCube n) := f (Function.update y i b)
            have sub (b) : depends (side b) (J.erase i) := by
              intro x y eq; apply h; intro j hj; by_cases e : j = i
              · simp [e]
              · simp [Function.update_of_ne e,eq j (mem_erase.mpr ⟨e,hj⟩)]
            have below (b) := ih (by omega) (side b) (J.erase i)
              (by rw [card_erase_of_mem mem]; omega) (sub b)
            have cmp u v : bad (d+1) f (r,u,v) ≤ bad d (side true) u + bad d (side false) v := by
              by_cases et : learnBySplitting find d (side true) u = side true <;>
                by_cases ef : learnBySplitting find d (side false) v = side false
              · have all : learnBySplitting find (d+1) f (r,u,v) = f := by
                  funext x; change
                    (if x i then learnBySplitting find d (side true) u x
                      else learnBySplitting find d (side false) v x) = f x
                  rw [et,ef]; cases b : x i <;> simp [side, ← b]
                simp [bad,all,et,ef]
              all_goals simp [bad,et,ef]; split <;> norm_num
            apply (expect_le_expect (fun u _ => expect_le_expect (fun v _ => cmp u v))).trans
            simp only [expect_add_distrib,Fintype.expect_const]; linarith [below true,below false]
        · have one : (𝔼 u, 𝔼 v, bad (d+1) f (r,u,v)) ≤ 1 := by
            have bound (u v) : bad (d+1) f (r,u,v) ≤ 1 := by unfold bad; split <;> norm_num
            apply (expect_le_expect fun u _ => (expect_le_expect fun v _ => bound u v).trans_eq
              (Fintype.expect_const 1)).trans_eq (Fintype.expect_const 1)
          simp [good]; linarith
      rw [avg_split]; apply (expect_le_expect fun r _ => point r).trans
      rw [expect_add_distrib,Fintype.expect_const,pow_succ]; dsimp only [M]; linarith
  exact go k le_rfl

/-- **Random examples for a restricted junta.** In a uniform $n$-bit example, fix a set $J$
of coordinate positions and a bit pattern on them. The probability that the example matches
that pattern is $2^{-|J|}$. Given a match, the remaining bits are uniform: each particular
extension has conditional probability $1/2^{|J^c|}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.31, pp. 167–168, asks for the reduction of Lemma 6.37. The exact
matching and conditional extension probabilities for a uniform restricted example are proved
here. -/
theorem restriction_example_probability {n : ℕ} (J : Finset (Fin n)) (z : BoolCube n) :
    let good := univ.filter fun x : BoolCube n => ∀ i ∈ J, x i = z i
    (good.card : ℝ)/2^n = 1/2^J.card ∧ ∀ x ∈ good,
      ((good.filter (· = x)).card : ℝ) / good.card = 1/2^Jᶜ.card := by
  classical
  intro good
  let e : good ≃ (↥Jᶜ → Bool) := {
    toFun := fun x i => x.val i
    invFun := fun y => ⟨fun i => if h : i ∈ J then z i else y ⟨i,mem_compl.mpr h⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [hi]⟩⟩
    left_inv := by
      intro x; apply Subtype.ext; funext i; by_cases hi : i ∈ J
      · simp [hi,(mem_filter.mp x.property).2 i hi]
      · simp [hi]
    right_inv := by intro y; funext i; simp [mem_compl.mp i.property] }
  have count : good.card = 2^Jᶜ.card := by
    simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] using Fintype.card_congr e
  have add : Jᶜ.card + J.card = n := by simp
  constructor
  · rw [count,Nat.cast_pow,Nat.cast_ofNat];
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add,add,one_mul]
  · intro x hx; simp [filter_eq',hx,count]

end BooleanCube
