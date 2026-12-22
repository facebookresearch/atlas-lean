/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A rectangular set of residue representatives for a quadratic ideal -/

namespace MetaMathlibExt
open NumberField Ideal
open scoped NumberField

/-- **A triangular quadratic ideal has a rectangular set of residue representatives.**
Let $(1,\omega)$ be an integral basis of a quadratic number field. If the ideal $I$ is the
lattice generated over the integers by $n$ and $m(b+\omega)$ with positive $n,m$, then
$r+s\omega$, with $0\le r<n$ and $0\le s<m$, represents each residue class exactly once.
In particular the absolute ideal norm is $nm$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§7, Lemma 7.4 and Proposition 7.5, pp. 12–13. -/
public theorem quadratic_ideal_rectangular_residue_system {K : Type*} [Field K] [NumberField K]
    (ω : 𝓞 K) (e : ℤ × ℤ ≃+ 𝓞 K) (he : ∀ x y : ℤ, e (x, y) = x + y * ω)
    (I : Ideal (𝓞 K)) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b : ℤ)
    (hI : ∀ z, z ∈ I ↔ ∃ k l : ℤ, z = e (n * k + m * b * l, m * l)) :
    Function.Bijective (fun v : Fin n × Fin m ↦
      Ideal.Quotient.mk I ((v.1.val : 𝓞 K) + v.2.val * ω)) ∧ Ideal.absNorm I = n * m := by
  let f (v : Fin n × Fin m) := (Ideal.Quotient.mk I) (e (v.1.val,v.2.val))
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨r,s⟩ ⟨r',s'⟩ H
      obtain ⟨k,l,E⟩ := (hI _).mp (Ideal.Quotient.eq.mp H)
      rw [← map_sub] at E; have V := e.injective E
      have A := congrArg Prod.fst V; have B := congrArg Prod.snd V
      change (r.val:ℤ)-r'.val=n*k+m*b*l at A
      change (s.val:ℤ)-s'.val=m*l at B
      have sr : (s.val:ℤ)-s'.val=0 := by
        apply Int.eq_zero_of_abs_lt_dvd ⟨l,B⟩ (abs_lt.mpr ⟨?_,?_⟩) <;> omega
      have L : l=0 := by rcases mul_eq_zero.mp (B ▸ sr) with M|M <;> omega
      rw [L] at A; simp only [mul_zero,add_zero] at A
      have rr : (r.val:ℤ)-r'.val=0 := by
        apply Int.eq_zero_of_abs_lt_dvd ⟨k,A⟩ (abs_lt.mpr ⟨?_,?_⟩) <;> omega
      exact Prod.ext (Fin.ext (show r.val=r'.val by omega)) (Fin.ext (show s.val=s'.val by omega))
    · intro z; obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective u
      let q := y / m; let t := x-m*b*q
      have M : (0:ℤ)<m := by exact_mod_cast hm
      have N : (0:ℤ)<n := by exact_mod_cast hn
      let r : Fin n := ⟨(t%n).toNat,by have := Int.emod_lt_of_pos t N; omega⟩
      let s : Fin m := ⟨(y%m).toNat,by have := Int.emod_lt_of_pos y M; omega⟩
      refine ⟨(r,s),?_⟩; symm; apply Ideal.Quotient.eq.mpr; apply (hI _).mpr
      refine ⟨t/n,q,?_⟩; rw [← map_sub]; congr 1; apply Prod.ext
      · change x-(r.val:ℤ)=n*(t/n)+m*b*q
        have R : (r.val:ℤ)=t%n := Int.toNat_of_nonneg (Int.emod_nonneg _ N.ne')
        rw [R]; have H := Int.mul_ediv_add_emod t n; dsimp [t] at *; linarith
      · change y-(s.val:ℤ)=m*q
        have S : (s.val:ℤ)=y%m := Int.toNat_of_nonneg (Int.emod_nonneg _ M.ne')
        rw [S]; have H := Int.mul_ediv_add_emod y m; dsimp [q]; linarith
  refine ⟨?_,?_⟩
  · simpa [f,he] using bij
  · let : Infinite (𝓞 K) := Infinite.of_injective e e.injective
    rw [Ideal.absNorm_apply]
    change Nat.card (𝓞 K ⧸ I) = n*m
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_fin,Nat.card_fin]

end MetaMathlibExt
