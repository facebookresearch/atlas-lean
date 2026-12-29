/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Coprod23SignRuns

/-!
# Concrete seams in the order-two/order-three free product

An order-two cancellation exposes an order-three merge; the merge can create a third
run from two one-run inputs. The total-cancellation example checks that
the reduced word of `u * (s * r⁻¹ * s * r⁻¹)` is empty.
-/

namespace Coprod23

open Monoid.CoprodI (Word of)

private abbrev S : Letter := ⟨false, s₂⟩
private abbrev P : Letter := ⟨true, r₃⟩
private abbrev N : Letter := ⟨true, r₃⁻¹⟩

private theorem s₂_ne_one : s₂ ≠ 1 := by decide
private theorem r₃_ne_one : r₃ ≠ 1 := by decide
private theorem sq_s : s * s = 1 := by
  rw [s, ← of.map_mul, show s₂ * s₂ = 1 by decide, of.map_one]

private theorem sq_r : r * r = r⁻¹ := by
  rw [r, ← of.map_mul, show r₃ * r₃ = r₃⁻¹ by decide]
  exact map_inv (of (i := true)) r₃

private theorem word_of_list (xs : List Letter) (hn : ∀ x ∈ xs, x.2 ≠ 1)
    (hc : List.IsChain (fun x y : Letter ↦ x.1 ≠ y.1) xs) :
    (Word.equiv (xs.map (fun x ↦ of x.2)).prod).toList = xs :=
  congrArg Word.toList (Word.equiv.apply_symm_apply ⟨xs, hn, hc⟩)

private def u : FreeProduct := r * s * r * s
private def v : FreeProduct := s * r * s * r

private theorem word_u : (Word.equiv u).toList = [P, S, P, S] := by
  simpa [u, s, r, mul_assoc] using
    word_of_list [P, S, P, S] (by simp [s₂_ne_one, r₃_ne_one])
      (by simp [List.isChain_cons_cons])

private theorem word_v : (Word.equiv v).toList = [S, P, S, P] := by
  simpa [v, s, r, mul_assoc] using
    word_of_list [S, P, S, P] (by simp [s₂_ne_one, r₃_ne_one])
      (by simp [List.isChain_cons_cons])

-- Cancel `s * s` at the seam. The exposed `r * r` then merges into `r⁻¹`.
private theorem word_uv : (Word.equiv (u * v)).toList = [P, S, N, S, P] := by
  have h : u * v = r * s * r⁻¹ * s * r := by
    calc
      u * v = (r * s) * (r * (s * s) * r) * (s * r) := by simp [u, v, mul_assoc]
      _ = r * s * r⁻¹ * s * r := by simp [sq_s, sq_r, mul_assoc]
  rw [h]
  simpa [s, r, mul_assoc] using
    word_of_list [P, S, N, S, P] (by simp [s₂_ne_one, r₃_ne_one])
      (by simp [List.isChain_cons_cons])

private theorem sharp_client : ρ (u * v) = ρ u + ρ v + 1 := by
  rw [ρ, word_uv, ρ, word_u, ρ, word_v]
  decide

/-- The one-run error term is sharp: `s * s` cancels and `r * r` merges. -/
public theorem rho_mul_sharp : ∃ x y : FreeProduct, ρ (x * y) = ρ x + ρ y + 1 :=
  ⟨u, v, sharp_client⟩

example : ρ (u * v) ≤ ρ u + ρ v + 1 := rho_mul_le u v

example : ∃ e : Bool, sign N = some e ∧ sign N = some e ∧
    sign ⟨true, r₃⁻¹ * r₃⁻¹⟩ = some (!e) :=
  merge_sign r₃⁻¹ r₃⁻¹ (inv_ne_one.mpr r₃_ne_one) (inv_ne_one.mpr r₃_ne_one) (by decide)

-- In contrast, `r` meets its inverse after the first `s * s` cancellation;
-- the resulting second `s * s` cancellation leaves just `r * r⁻¹`.
example : (Word.equiv (u * (s * r⁻¹ * s * r⁻¹))).toList = [] := by
  have h : u * (s * r⁻¹ * s * r⁻¹) = 1 := by
    calc
      u * (s * r⁻¹ * s * r⁻¹) = r * (s * (r * (s * s) * r⁻¹) * s) * r⁻¹ := by
        simp [u, mul_assoc]
      _ = 1 := by simp [sq_s]
  rw [h]
  exact word_of_list [] (by simp) (by simp)

example : ρ ((s * r * s * r⁻¹) ^ (7 : ℕ)) = 14 := rho_alternating_pow 7

example : ρ (s * (s * r) ^ (-7 : ℤ) * s⁻¹) ≤ 1 := rho_s_conj_sr_zpow_le (-7)

end Coprod23
