/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Verifier
import Mathlib.Tactic.Linarith

/-!
# Membership in NP of the threshold problems

The verifier of `Verifier` runs in polynomial time and its certificates are polynomially short, so
each threshold problem at a finite cutoff is in NP.
-/

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)

variable {α : Type} [BitstringEncoding α] {E E₁ E₂ S : α → List (ℕ × ℕ)}
  {C L P R : α → List ℕ} {u : α → List Bool} {t v c b : α → ℕ} {r k : ℕ}

private theorem poly_range_mul (k : ℕ) (hu : PolyRaw u) :
    PolyRaw fun a => List.range (k * (u a).length) := by
  refine (PolyRaw.range_length_comp (PolyRaw.flatMap_const (List.range k)
    (f := fun _ a => u a) fun _ _ => hu)).congr fun a => ?_
  congr 1
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

@[local fun_prop]
private theorem poly_cov (hE : PolyRaw E) (hv : PolyRaw v) : PolyRaw fun a => cov (E a) (v a) := by
  unfold cov; fun_prop

@[local fun_prop]
private theorem poly_cls (hR : PolyRaw R) (hL : PolyRaw L) (ht : PolyRaw t) :
    PolyRaw fun a => cls (R a) (L a) (t a) := by
  unfold cls; fun_prop

@[local fun_prop]
private theorem poly_clsVal (h₁ : PolyRaw E₁) (h₂ : PolyRaw E₂) (hC : PolyRaw C) :
    PolyRaw fun a => clsVal r (E₁ a) (E₂ a) (C a) := by
  unfold clsVal; fun_prop

private theorem poly_labScore (h₁ : PolyRaw E₁) (h₂ : PolyRaw E₂) (hR : PolyRaw R)
    (hL : PolyRaw L) :
    PolyRaw fun a => labScore r (R a) (E₁ a) (E₂ a) (L a) := by
  unfold labScore
  exact .listSum (.listMap hR (by fun_prop))

@[local fun_prop]
private theorem poly_closedB (hE : PolyRaw E) (hL : PolyRaw L) :
    PolyRaw fun a => closedB (E a) (L a) := by
  unfold closedB; fun_prop

@[local fun_prop]
private theorem poly_liftIdx (hv : PolyRaw v) (hc : PolyRaw c) :
    PolyRaw fun a => liftIdx (v a) (c a) := by
  unfold liftIdx; fun_prop

@[local fun_prop]
private theorem poly_resList (hE : PolyRaw E) (hS : PolyRaw S) :
    PolyRaw fun a => resList (E a) (S a) := by
  unfold resList; fun_prop

private theorem poly_adjB (hv : PolyRaw v) (hE : PolyRaw E) :
    PolyRaw fun a => adjB (v a) (E a) := by
  unfold adjB
  exact .and_comp (.listPairwise (R := fun _ e f => !decide (e = f)) hE (by fun_prop))
    (by fun_prop)

private theorem poly_genB (hE : PolyRaw E) : PolyRaw fun a => genB (E a) := by
  unfold genB; fun_prop

@[local fun_prop]
private theorem poly_mate (hv : PolyRaw v) : PolyRaw fun a => mate (v a) := by
  unfold mate; fun_prop

private theorem poly_rankB (hR : PolyRaw R) (hE : PolyRaw E) (hP : PolyRaw P) :
    PolyRaw fun a => rankB (R a) (E a) (P a) := by
  unfold rankB; fun_prop

private theorem poly_layB (layout : Layout) (hR : PolyRaw R) (hE : PolyRaw E) (hP : PolyRaw P) :
    PolyRaw fun a => layB layout (R a) (E a) (P a) := by
  cases layout with
  | linear => exact poly_rankB hR hE hP
  | circular => unfold layB; fun_prop
  | unrestricted => exact .const true

private theorem poly_verify (layout : Layout) (r : ℕ) : PolyRaw (verify layout r) := by
  have hu : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.1.1.1 := by fun_prop
  have hs : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.1.1.2.1 := by fun_prop
  have hd : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.1.1.2.2 := by fun_prop
  have hb : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.1.2 := by fun_prop
  have hS : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.2.1 := by fun_prop
  have hL : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.2.2.1 := by fun_prop
  have h₁ : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.2.2.2.1 := by fun_prop
  have h₂ : PolyRaw fun p : (InstanceData × ℕ) × Cert => p.2.2.2.2 := by fun_prop
  have hn (k : ℕ) : PolyRaw fun p : (InstanceData × ℕ) × Cert => k * p.1.1.1.length :=
    .natMul (.const k) (.length_comp hu)
  have hr := poly_resList hs hS
  exact .and_comp (.and_comp (.all_comp hu .snd) (.and_comp (poly_adjB (hn 2) hs)
    (.and_comp (poly_adjB (hn 4) hd) (.and_comp (poly_genB hs) (.and_comp (poly_genB hd)
      (.and_comp (poly_layB layout (poly_range_mul 2 hu) hs h₁)
        (poly_layB layout (poly_range_mul 4 hu) hd h₂)))))))
    (.and_comp (poly_closedB hr hL) (.and_comp (poly_closedB hd hL) (.not_comp (.decide_lt
      (.natAdd hb (poly_labScore hr hd (poly_range_mul 4 hu) hL)) (hn 4)))))

/-- **Each threshold problem at a finite cutoff is in NP**, for every layout. -/
public theorem language_mem_NP (layout : Layout) (r : ℕ) :
    language layout (.finite r) ∈ NP := by
  classical
  have hn : PolyCanonical ℕ := polyCanonical_nat
  have hp : PolyCanonical (List (ℕ × ℕ)) := polyCanonical_list (polyCanonical_prod hn hn)
  have hl : PolyCanonical (List ℕ) := polyCanonical_list hn
  have hn' := FrameLoop.polyDecodable_nat
  have hp' := FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod hn' hn')
  have hl' := FrameLoop.polyDecodable_list hn'
  refine mem_NP_of_polyRaw (α := InstanceData × ℕ) (β := Cert)
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod hp hp)) hn)
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)
      (FrameLoop.polyDecodable_prod hp' hp')) hn')
    (polyCanonical_prod hp (polyCanonical_prod hl (polyCanonical_prod hl hl)))
    (FrameLoop.polyDecodable_prod hp' (FrameLoop.polyDecodable_prod hl'
      (FrameLoop.polyDecodable_prod hl' hl')))
    (P := fun a => WellFormed layout a.1 ∧ ∃ choose, resolutionCost (.finite r) a.1 choose ≤ a.2)
    (fun x => ?_) (poly_verify layout r) (fun a c h => ?_)
    (Polynomial.C 164 * Polynomial.X ^ 2 + Polynomial.C 22 * Polynomial.X + Polynomial.C 3)
    fun a h => ?_
  · unfold language
    cases bitDecode (α := InstanceData × ℕ) x with
    | none => simp
    | some a => simp
  · rw [verify, Bool.and_eq_true] at h
    have hw := wellFormed_of_wellFormedB h.1
    exact ⟨hw, cost_of_costB hw h.2⟩
  · obtain ⟨⟨u, s, d⟩, b⟩ := a
    obtain ⟨hw, hc⟩ := h
    obtain ⟨ρ₁, ρ₂, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, hB⟩ := exists_wellFormedB hw
    obtain ⟨S, L, hsub, ⟨hlL, hrL⟩, hC⟩ := exists_costB hw hc
    refine ⟨(S, L, ρ₁, ρ₂), by rw [verify, hB, hC]; rfl, ?_⟩
    simp only at hl1 hr1 hl2 hr2 hlL hrL hsub
    set x := (bitEncode (((u, s, d), b) : InstanceData × ℕ)).length with hx
    have h1 : u.length ≤ x := (PolyRaw.length_le_encode_list u).trans
      ((PolyRaw.length_encode_fst_le (u, s, d)).trans
        (PolyRaw.length_encode_fst_le ((u, s, d), b)))
    have h2 : (bitEncode s).length ≤ x := (PolyRaw.length_encode_fst_le (s, d)).trans
      ((PolyRaw.length_encode_snd_le (u, s, d)).trans
        (PolyRaw.length_encode_fst_le ((u, s, d), b)))
    have h3 : (bitEncode S).length ≤ x * (2 * x + 1) := by
      refine (PolyRaw.length_encode_list_le S x fun e he => ?_).trans
        (Nat.mul_le_mul_right _ ?_)
      · exact (PolyRaw.length_encode_mem_le (hsub.subset he)).trans h2
      · exact hsub.length_le.trans ((PolyRaw.length_le_encode_list s).trans h2)
    have big {l : List ℕ} {k : ℕ} (hk : k ≤ 4) (hl : l.length = k * u.length)
        (hle : ∀ y ∈ l, y ≤ k * u.length) : (bitEncode l).length ≤ 4 * x * (2 * (4 * x) + 1) := by
      have h4 : k * u.length ≤ 4 * x := Nat.mul_le_mul hk h1
      exact (list_nat_encode_length_le l _ fun y hy => Nat.size_le.mpr
        (((hle y hy).trans h4).trans_lt Nat.lt_two_pow_self)).trans
          (Nat.mul_le_mul_right _ (hl.le.trans h4))
    have hL := big (by omega) hlL hrL
    have hρ₁ := big (by omega) hl1 hr1
    have hρ₂ := big (by omega) hl2 hr2
    simp only [PolyRaw.length_encode_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
