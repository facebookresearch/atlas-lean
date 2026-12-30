/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Robust recovery of bucket equality behind affine offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses collisions in a static address table. The noisy
off-diagonal partition inverse and sharp uncertainty threshold are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NoisyAffinityDirectoryPartitions

/-- **Affinity of a named ordered pair behind arbitrary row and column offsets.**
A common address adds its bucket's positive bonus to the readout. Different-bucket
pairs have no bonus. Only unequal keys are inspected; the diagonal is not data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses keys colliding at static addresses. The
pair-affinity readout with two nuisance offsets per key is defined here. -/
def affinity {I A : Type*} [DecidableEq A] (h : I → A) (x y : I → ℝ) (g : A → ℝ) (i j : I) :=
  x i+y j+(if h i=h j then g (h i) else 0)

private theorem direction {I C D : Type*} (u : ℝ) [DecidableEq C] [DecidableEq D]
      (p : I → C) (q : I → D)
      (a b c d : I → ℝ) (w : C → ℝ) (v : D → ℝ) (n : ℝ) (small : 2 * n < u)
      (price : ∀ i, u ≤ w (p i)) (partner : ∀ i, ∃ j, j ≠ i ∧ p j = p i)
      (close : ∀ i j, i ≠ j → |affinity p a b w i j - affinity q c d v i j| ≤ n)
      i j (same : q i = q j) :
      p i=p j := by
    by_contra diff; obtain ⟨k,ki,pk⟩ := partner i; obtain ⟨l,lj,pl⟩ := partner j
    have il : i≠l := fun eq ↦ diff (eq ▸ pl); have jk : j≠k := fun eq ↦ diff ((eq ▸ pk).symm)
    have a1 := (abs_le.mp (close i k ki.symm)).2; have a2 := (abs_le.mp (close j l lj.symm)).2
    have a3 := (abs_le.mp (close i l il)).1; have a4 := (abs_le.mp (close j k jk)).1
    dsimp only [affinity] at a1 a2 a3 a4
    simp only [pk,pl,diff,Ne.symm diff,same,ite_true,ite_false] at a1 a2 a3 a4
    linarith only [a1,a2,a3,a4,price i,price j,small]

/-- **The critical sup-norm noise radius for a hidden bucket partition is one quarter.**
Allow candidate directories with different address alphabets. In each model every
occupied bucket contains at least two keys and every occupied bonus is at least
$u>0$. If the sup errors of the two candidates against a common observed table are
bounded by $e,f$ with $2(e+f)<u$, their equality partitions coincide. In particular
one common error bound below $u/4$ suffices. At $u=1$, four labeled keys suffice
to give incompatible partitions and an observed table within $1/4$ of both.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses the equality of hash addresses to describe
collisions. The sharp separation threshold in the presence of unknown offsets is derived here. -/
theorem threshold {I A B : Type*} [DecidableEq A] [DecidableEq B] (h : I → A) (H : I → B)
    (x y X Y : I → ℝ) (g : A → ℝ) (G : B → ℝ) (m : I → I → ℝ) (u e f : ℝ)
    (live : ∀ i, u ≤ g (h i) ∧ u ≤ G (H i)) (gap : 2 * (e + f) < u)
    (pairs : ∀ i, (∃ j, j ≠ i ∧ h j = h i) ∧ ∃ k, k ≠ i ∧ H k = H i)
    (obs : ∀ i j, i ≠ j → |affinity h x y g i j - m i j| ≤ e ∧ |affinity H X Y G i j - m i j| ≤ f) :
    (∀ i j,h i=h j ↔ H i=H j) ∧
      (let a := fun _ : Bool × Bool ↦ false; let b := fun i : Bool × Bool ↦ i.1
       let T := fun (i j : Bool × Bool) ↦ if i.1=j.1 then (5/4:ℝ) else 3/4
       a (false,false)=a (true,true) ∧ b (false,false)≠b (true,true) ∧ ∀ i j,i≠j →
         |affinity a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) i j-T i j|≤1/4 ∧
         |affinity b (fun _ ↦ 1/2) (fun _ ↦ 0) (fun _ ↦ 1) i j-T i j|≤1/4) := by
  classical
  have close i j (ne : i≠j) : |affinity h x y g i j-affinity H X Y G i j|≤e+f := by
    obtain ⟨a,b⟩ := obs i j ne
    calc _ ≤ |affinity h x y g i j-m i j|+|m i j-affinity H X Y G i j| := abs_sub_le ..
         _ ≤ _ := add_le_add a (by simpa only [abs_sub_comm (m i j)] using b)
  constructor
  · intro i j; exact ⟨direction u H h X Y x y G g (e+f) gap (fun i ↦ (live i).2)
      (fun i ↦ (pairs i).2) (fun i j ne ↦ by rw [abs_sub_comm]; exact close i j ne) i j,
      direction u h H x y X Y g G (e+f) gap (fun i ↦ (live i).1) (fun i ↦ (pairs i).1) close i j⟩
  · dsimp only; refine ⟨rfl,by decide,?_⟩; intro i j _; dsimp [affinity]; split <;> norm_num

end MathlibExt.Combinatorics.NoisyAffinityDirectoryPartitions
