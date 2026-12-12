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
# Early first-repeat bins with unknown reporting efficiencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses address collisions in a static directory.
Population and efficiency calibration from the first repeated address is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FirstRepeatDirectoryEfficiencies

/-- **Three raw first-repeat bins for a named address.** Draw $N>3$ keys uniformly
in random order without replacement. Report a first repeat at this address with
conditional probability $e$ irrespective of time and history. Let $s$ be the sum of
squared bucket loads and $n$ this bucket's load. At the fourth draw the two earlier keys outside this
address must have distinct addresses. The detector thins only the report, not the
underlying sampling or the definition of first repeat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions of static addresses. These
early without-replacement first-repeat observables are defined here. -/
noncomputable def bins (N s n e : ℝ) : ℝ × ℝ × ℝ :=
  let z := e*n*(n-1)/(N*(N-1)); let x := (N-n)/(N-2)
  (z,2*z*x,3*z*((N-n)^2-(s-n^2))/((N-2)*(N-3)))

/-- **Two different repeat-capable loads calibrate population size and every monitored bucket.**
Assume each monitored bucket has at least two keys and positive reporting efficiency;
two monitored loads differ, and both total populations exceed three. Compare the raw
first-repeat bins at draws two through four. Equality identifies total size, the global
sum of squared loads, and all named loads and efficiencies. Unmonitored buckets enter
only via the two population totals. The identities allow real parameters as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses static hash collisions. The
population-and-efficiency inverse from labeled first-repeat times is proved here. -/
theorem identify {I : Type*} (n e m f : I → ℝ) (N M s t : ℝ) (i j : I)
    (big : 3 < N) (alt : 3 < M) (nl : ∀ k, 2 ≤ n k ∧ 0 < e k)
    (ml : ∀ k, 2 ≤ m k ∧ 0 < f k) (diff : n i ≠ n j) :
    (∀ k,bins N s (n k) (e k)=bins M t (m k) (f k)) ↔ N=M ∧ s=t ∧ n=m ∧ e=f := by
  constructor
  · intro obs; let x := fun k ↦ (N-n k)/(N-2)
    have hN : 0<N-2 := by linarith
    have hM : 0<M-2 := by linarith
    have kN : 0<N-3 := by linarith
    have kM : 0<M-3 := by linarith
    have denN : 0<N*(N-1) := mul_pos (by linarith) (by linarith)
    have ratios k : n k=N-(N-2)*x k ∧ m k=M-(M-2)*x k ∧
        ((N-n k)^2-(s-(n k)^2))/((N-2)*(N-3))=((M-m k)^2-(t-(m k)^2))/((M-2)*(M-3)) := by
      obtain ⟨nz,pe⟩ := nl k; have z := obs k; simp only [bins,Prod.mk.injEq] at z
      obtain ⟨p,q,r⟩ := z; rw [← p] at q r
      let base := e k*n k*(n k-1)/(N*(N-1)); have pos : 0<base :=
        div_pos (mul_pos (mul_pos pe (by linarith)) (by linarith)) denN
      have q' : x k=(M-m k)/(M-2) := mul_left_cancel₀ (mul_ne_zero (by norm_num) pos.ne') q
      have u : x k*(N-2)=N-n k := div_mul_cancel₀ _ hN.ne'
      have v := (eq_div_iff hM.ne').mp q'
      refine ⟨by linarith only [u],by linarith only [v],?_⟩
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℝ)≠0) pos.ne')
      change (3*base)*_/(_*_)=(3*base)*_/(_*_) at r
      rwa [mul_div_assoc (3*base),mul_div_assoc (3*base)] at r
    have varying : x i≠x j := by
      intro z; apply diff; rw [(ratios i).1,(ratios j).1,z]
    have le k : x k≤1 := (div_le_one hN).mpr (by have h := (nl k).1; linarith only [h])
    let U := N-2; let V := M-2
    have form (A h Z r v : ℝ) (b : r=A-h*v) :
        (A-r)^2-(Z-r^2)=2*h^2*v^2-2*A*h*v+A^2-Z := by rw [b]; ring
    have row k : (2*U^2*(x k)^2-2*N*U*x k+N^2-s)*(V*(V-1))=
        (2*V^2*(x k)^2-2*M*V*x k+M^2-t)*(U*(U-1)) := by
      obtain ⟨a,b,c⟩ := ratios k
      have h := (div_eq_div_iff (mul_pos hN kN).ne' (mul_pos hM kM).ne').mp c
      rw [form N U s _ _ a,form M V t _ _ b] at h
      dsimp [U,V] at *; linear_combination h
    have fac : 2*(x i-x j)*(x i+x j-3)*U*V*(V-U)=0 := by
      have h := row i; have k := row j; dsimp only [U,V] at *; linear_combination h-k
    have neq : x i+x j-3≠0 := by linarith only [le i,le j]
    have z := (mul_eq_zero.mp fac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr varying)) neq) hN.ne') hM.ne')
    have total : M=N := by dsimp [U,V] at z; linarith only [z]
    subst M; have sizes : n=m := funext (fun k ↦ (ratios k).1.trans (ratios k).2.1.symm)
    subst m; have r := (ratios i).2.2; have den := (mul_pos hN kN).ne'
    have st : s=t := by have w := (div_left_inj₀ den).mp r; linarith only [w]
    refine ⟨rfl,st,rfl,funext (fun k ↦ ?_)⟩
    have h := congrArg Prod.fst (obs k); dsimp only [bins] at h
    have pos : 0<n k*(n k-1) := by
      have u := (nl k).1; exact mul_pos (by linarith) (by linarith)
    have q := (div_left_inj₀ denN.ne').mp h
    apply mul_right_cancel₀ pos.ne'; linear_combination q
  · rintro ⟨rfl,rfl,rfl,rfl⟩ k; rfl

end MathlibExt.Combinatorics.FirstRepeatDirectoryEfficiencies
