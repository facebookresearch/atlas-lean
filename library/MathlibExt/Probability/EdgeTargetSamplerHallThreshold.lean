/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Uniform minimax proposals for unknown edge targets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines an averaging sampler. Here a single importance
proposal must protect against a graph of two-address targets.
-/

@[expose] public section
namespace MathlibExt.Probability.EdgeTargetSamplerHallThreshold
open Finset Filter Topology

/-- **Second-moment bill for an edge target in relative-uniform proposal units.**
The proposal gives mass $u_i/N$ to address $i$. For a target supported equally on two
distinct endpoints, require strictly positive proposal mass at both endpoints for the
importance interpretation. Its importance second moment is then $N/4$ times this bill.
Thus uniform sampling charges two on every edge, independently of the
edge family. The theorem uses the same algebra for symmetric neighbor lists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan samples addresses for averaging. Here the unknown target
is a pair and the design varies the address probabilities. -/
noncomputable def risk {I : Type*} (u : I → ℝ) (i j : I) := 1/u i+1/u j

/-- **A permutation supported on the allowed edges is the exact flat-design certificate.**
The address set is finite, its partner lists are symmetric, and at least one edge exists. A
cycle cover
means a permutation selecting a listed partner at each address; two-cycles are
allowed. With a cover, the only unit-average positive design charging at most
two everywhere is flat. Without one, a single design charges strictly less than
two on every edge. This needs no regularity of degrees or vertex transitivity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers. The graph restriction on the
possible targets and the strict perturbation from a Hall-deficient set are derived here. -/
theorem threshold {I : Type*} [Fintype I] (N : I → Finset I) (o j₀ : I)
    (live : j₀ ∈ N o) (sym : ∀ i j, j ∈ N i → i ∈ N j) :
    let cover := ∃ σ : I ≃ I,∀ i,σ i∈N i
    let legal := fun u : I → ℝ ↦ (∀ i,0<u i) ∧ (∑ i,u i)=(Fintype.card I:ℝ)
    (cover ↔ ¬∃ u,legal u ∧ ∀ i j,j∈N i → risk u i j<2) ∧
      (cover → ∀ u,legal u → ((∀ i j,j∈N i → risk u i j≤2) ↔ ∀ i,u i=1)) := by
  classical
  intro cover legal; let n : ℝ := Fintype.card I
  have pn : 0<n := by dsimp only [n]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  have bound (cov : cover) u (ok : legal u) (r : ∀ i j,j∈N i → risk u i j≤2) : ∀ i,u i=1 := by
    obtain ⟨σ,h⟩ := cov; have avg := sum_le_sum (s:=(univ : Finset I)) (fun i _ ↦ r i (σ i) (h i))
    dsimp only [risk] at avg; rw [sum_add_distrib,σ.sum_comp (fun i ↦ 1/u i)] at avg
    simp only [sum_const,card_univ,nsmul_eq_mul] at avg
    have one i : (u i-1)^2/u i=u i-2+1/u i := by field_simp [(ok.1 i).ne']; ring
    have id := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ one i)
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,ok.2] at id
    have nn i (_ : i∈(univ : Finset I)) := div_nonneg (sq_nonneg (u i-1)) (ok.1 i).le
    have z := (sum_eq_zero_iff_of_nonneg nn).mp
      (le_antisymm (by linarith only [avg,id]) (sum_nonneg nn))
    intro i
    have s := (div_eq_zero_iff.mp (z i (mem_univ _))).resolve_right (ok.1 i).ne'
    nlinarith only [s]
  refine ⟨⟨?_,?_⟩,fun c u ok ↦ ⟨bound c u ok,?_⟩⟩
  · intro cov; rintro ⟨u,ok,improve⟩; have flat := bound cov u ok (fun i j e ↦ (improve i j e).le)
    have e := improve o j₀ live; norm_num [risk,flat] at e
  · intro notBetter; by_contra missing; apply notBetter
    have bad : ¬∀ S : Finset I,S.card≤(S.biUnion N).card := by
      intro h; obtain ⟨f,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
      exact missing ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,ok⟩
    push Not at bad; obtain ⟨S,less⟩ := bad; let T := S.biUnion N
    let c : ℝ := ((S.card:ℝ)-T.card)/n
    have pc : 0<c := div_pos (sub_pos.mpr (by exact_mod_cast less)) pn
    let b := fun (S : Finset I) i ↦ if i∈S then (1:ℝ) else 0
    let v := fun i ↦ c+b T i-b S i
    have sumB s : (∑ i,b s i)=(s.card:ℝ) := by simp [b,sum_ite_mem]
    have unit : (∑ i,v i)=0 := by
      dsimp only [v]
      rw [sum_sub_distrib,sum_add_distrib,sumB,sumB]
      simp only [sum_const,card_univ,nsmul_eq_mul]
      change n*c+_-_=0
      dsimp only [c]
      field_simp
      ring
    have enough i j (h : j∈N i) : 0<v i+v j := by
      have imp (k l : I) (e : l∈N k) : b S k≤b T l := by
        by_cases m : k∈S
        · have z : l∈T := mem_biUnion.mpr ⟨k,m,e⟩; simp [b,m,z]
        · simp only [b,ite_eq_right m]; split <;> norm_num
      dsimp only [v]; linarith only [imp i j h,imp j i (sym i j h),pc]
    have add : ∀ᶠ t in 𝓝 (0:ℝ),∀ i,0<1+t*v i := by
      apply Filter.eventually_all.mpr; intro i
      exact (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul_const _))).mem_nhds
        (by simp)
    have edges : ∀ᶠ t in 𝓝 (0:ℝ),∀ i j,j∈N i → 0<v i+v j+t*(2*v i*v j) := by
      apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
      by_cases h : j∈N i
      · have w := (isOpen_lt continuous_const
            (continuous_const.add (continuous_id.mul_const _))).mem_nhds (x:=(0:ℝ))
            (show 0<v i+v j+0*(2*v i*v j) by simpa using enough i j h)
        exact Filter.Eventually.mono w fun _ lt _ ↦ lt
      · exact Filter.Eventually.of_forall fun _ z ↦ False.elim (h z)
    have right := (add.and edges).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    obtain ⟨t,⟨pos,edge⟩,pt⟩ := (right.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t)).exists
    refine ⟨fun i ↦ 1+t*v i,⟨pos,?_⟩,?_⟩
    · rw [sum_add_distrib,←mul_sum,unit]; simp
    · intro i j h
      dsimp only [risk]
      rw [div_add_div _ _ (pos i).ne' (pos j).ne',div_lt_iff₀ (mul_pos (pos i) (pos j))]
      nlinarith only [mul_pos pt (edge i j h)]
  · intro flat i j _; norm_num [risk,flat]

end MathlibExt.Probability.EdgeTargetSamplerHallThreshold
