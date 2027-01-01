/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# A star or a triangle behind three noisy edge ports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan interprets random binary partitions as cuts. This inverse
compares two latent incidence structures under unknown positive readout gains.
-/

@[expose] public section
namespace MathlibExt.Probability.CalibratedCutStarTriangleFork

/-- **Mixed moment registers for three biased cut-edge ports.** Assume mutually independent
biased vertex signs and additive noise independent across ports and of the signs, with finite
moments through order three. Index the ports cyclically. Let $m_i$ be gain times mean sign
on edge $i$. If $x_i$ is the
positive bias of the vertex shared by edges $i,i+1$, put $v_i=1/x_i^2-1$.
The first two registers are their covariance and their mixed third cumulant
with the first port repeated. For a triangle the three-edge sign product is one;
for a star all three edges contain the same center. Dividing the three-way cumulant by the
product of the three mean signals gives the center sign's third central moment divided by
the cube of its mean. Offsets and private noise do not enter these mixed terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan considers random cuts. The biased edge-sign experiment and
independent, privately scaled observations are defined here. -/
noncomputable def readings (triangle : Bool) (m v : Fin 3 → ℝ) :=
  let c := fun i ↦ m i*m (i+1)*v i
  ((fun i ↦ (c i,-2*m i*c i)),m 0*m 1*m 2*(if triangle then
    (1+v 0)*(1+v 1)*(1+v 2)-1-v 0-v 1-v 2 else -2*v 0))

/-- **Three-port coincidence separates even equally biased triangles and stars.**
Both fits have strictly positive gains and strictly interior positive vertex
biases. At a triangle, $x_i$ is the bias shared by consecutive edges. At a star
all three $x_i$ coincide and $y_i$ is the bias of the private leaf on edge $i$.
The first two registers at each port recover the three shared biases and all
three attenuated means, but can coincide across the two topologies. The third
register fixes the topology. In a triangle all gains are then fixed; in a star
exactly the products of private leaf biases and gains must agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan studies random vertex cuts. This test from mixed moments
of three separately noisy edges and its star ambiguity are proved here. -/
theorem fork (t T : Bool) (x y g X Y G : Fin 3 → ℝ)
    (live : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ X i ∈ Set.Ioo (0 : ℝ) 1 ∧ y i ∈ Set.Ioo (0 : ℝ) 1 ∧
      Y i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < g i ∧ 0 < G i)
    (center : (t = false → ∀ i, x i = x 0) ∧ (T = false → ∀ i, X i = X 0)) :
    let obs := fun t (x y g : Fin 3 → ℝ) ↦ readings t
      (fun i ↦ g i*x i*(if t then x (i+2) else y i)) (fun i ↦ 1/(x i)^2-1)
    ((obs t x y g=obs T X Y G) ↔ t=T ∧ x=X ∧ (t=false → ∀ i,x i=X 0) ∧
      (if t then g=G else ∀ i,g i*y i=G i*Y i)) ∧
      (∀ b : ℝ,b∈Set.Ioo (0:ℝ) 1 →
        (obs true (fun _ ↦ b) (fun _ ↦ b) g).1=(obs false (fun _ ↦ b) (fun _ ↦ b) g).1 ∧
        (obs true (fun _ ↦ b) (fun _ ↦ b) g).2≠(obs false (fun _ ↦ b) (fun _ ↦ b) g).2) := by
  intro obs
  let m := fun i ↦ g i*x i*(if t then x (i+2) else y i)
  let M := fun i ↦ G i*X i*(if T then X (i+2) else Y i)
  let v := fun i ↦ 1/(x i)^2-1; let V := fun i ↦ 1/(X i)^2-1
  have pm i : 0<m i := by
    dsimp only [m]
    split <;> exact mul_pos (mul_pos (live i).2.2.2.2.1 (live i).1.1) (by grind)
  have pM i : 0<M i := by
    dsimp only [M]
    split <;> exact mul_pos (mul_pos (live i).2.2.2.2.2 (live i).2.1.1) (by grind)
  have vp {b : ℝ} (p : b∈Set.Ioo (0:ℝ) 1) : 0<1/b^2-1 := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (sq_pos_of_pos p.1)]
    nlinarith only [mul_pos (sub_pos.mpr p.2) (add_pos p.1 (by norm_num : (0:ℝ)<1))]
  have trip (v : Fin 3 → ℝ) (pv : ∀ i,0<v i) : 0<(1+v 0)*(1+v 1)*(1+v 2)-1-v 0-v 1-v 2 := by
    have e : (1+v 0)*(1+v 1)*(1+v 2)-1-v 0-v 1-v 2=v 0*v 1+v 0*v 2+v 1*v 2+v 0*v 1*v 2 := by ring
    rw [e]; have p := pv 0; have q := pv 1; have r := pv 2; positivity
  have tag (t : Bool) (m v : Fin 3 → ℝ) (pm : ∀ i,0<m i) (pv : ∀ i,0<v i) : 0<(readings t m
      v).2 ↔ t=true := by
    cases t
    · simp only [readings,Bool.false_eq_true,ite_false,iff_false,not_lt]
      have h := mul_pos (mul_pos (pm 0) (pm 1)) (pm 2)
      nlinarith only [mul_pos h (pv 0)]
    · simpa [readings] using mul_pos (mul_pos (mul_pos (pm 0) (pm 1)) (pm 2)) (trip v pv)
  constructor
  · constructor
    · intro eq; change readings t m v=readings T M V at eq
      have s := tag t m v pm (fun i ↦ vp (live i).1)
      have S := tag T M V pM (fun i ↦ vp (live i).2.1)
      rw [eq] at s; have same : t=T := by cases t <;> cases T <;> simp_all
      have mean i : m i=M i := by
        have c := congrArg (fun w : (Fin 3 → ℝ × ℝ) × ℝ ↦ (w.1 i).1) eq
        have z := congrArg (fun w : (Fin 3 → ℝ × ℝ) × ℝ ↦ (w.1 i).2) eq
        dsimp only [readings] at c z; rw [←c] at z
        apply mul_right_cancel₀ (mul_pos (mul_pos (pm i) (pm (i+1))) (vp (live i).1)).ne'
        linear_combination -z/2
      have bias i : x i=X i := by
        have c := congrArg (fun w : (Fin 3 → ℝ × ℝ) × ℝ ↦ (w.1 i).1) eq
        dsimp only [readings] at c; rw [←mean,←mean] at c
        have val := mul_left_cancel₀ (mul_pos (pm i) (pm (i+1))).ne' c
        dsimp only [v,V] at val; field_simp [(live i).1.1.ne',(live i).2.1.1.ne'] at val
        nlinarith only [val,(live i).1.1,(live i).2.1.1]
      refine ⟨same,funext bias,fun h i ↦ (center.1 h i).trans (bias 0),?_⟩; subst T; cases t
      · simp only [Bool.false_eq_true,ite_false]; intro i; have z := mean i
        change g i*x i*y i=G i*X i*Y i at z; rw [←bias] at z
        apply mul_right_cancel₀ (live i).1.1.ne'; linear_combination z
      · simp only [ite_true]
        funext i
        have z := mean i
        change g i*x i*x (i+2)=G i*X i*X (i+2) at z
        rw [←bias,←bias] at z
        apply mul_right_cancel₀ (mul_pos (live i).1.1 (live (i+2)).1.1).ne'
        linear_combination z
    · rintro ⟨rfl,rfl,_,eq⟩; cases t
      · simp only [Bool.false_eq_true,ite_false] at eq
        have mu i : g i*x i*y i=G i*x i*Y i := by
          linear_combination x i*(eq i)
        simp only [obs,Bool.false_eq_true,ite_false,mu]
      · simp only [ite_true] at eq; rw [eq]; rfl
  · intro b pb; let m := fun i ↦ g i*b*b; let v := fun _ : Fin 3 ↦ 1/b^2-1
    have p i : 0<m i := mul_pos (mul_pos (live i).2.2.2.2.1 pb.1) pb.1
    have a := (tag true m v p (fun _ ↦ vp pb)).mpr rfl
    have h := (tag false m v p (fun _ ↦ vp pb)).not.mpr (by decide)
    exact ⟨rfl,fun eq ↦ h (eq ▸ a)⟩

end MathlibExt.Probability.CalibratedCutStarTriangleFork
