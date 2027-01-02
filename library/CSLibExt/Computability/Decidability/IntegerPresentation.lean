/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.HilbertTenthOverRing

/-!
# The integers as a computably presented ring

The integers are coded by natural numbers through Mathlib's encoding of `ℤ`: for `a ∈ ℕ`, the
code `2a` stands for `a` and the code `2a + 1` for `-a - 1`. This coding is a computable
presentation of `ℤ` (`Cslib.Decidability.HilbertTenth.ComputablePresentation`): every natural
number is a code, and equality, addition and multiplication are computable on codes.

## Main definitions

* `intPresentation`: the computable presentation of `ℤ` by Mathlib's integer codes.

## Implementation notes

* The coding is `Encodable.decode` for Mathlib's instance `Int.encodable`, which sends `n` to
  `Equiv.intEquivNat.symm n`; every natural number decodes to an integer.
* Integer addition and multiplication are shown primitive recursive on these codes through the
  nonnegative and nonpositive parts of an integer. Main proves addition in the same way in a private
  lemma of `CSLibExt.Computability.Decidability.LatticeSubshift`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.HilbertTenth

open Encodable

-- The nonnegative part of an integer is primitive recursive on Mathlib's interleaved codes.
private theorem primrec_int_toNat : Primrec (fun z : ℤ => z.toNat) := by
  have even : PrimrecPred (fun z : ℤ => encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0)
  have half : Primrec (fun z : ℤ => encode z / 2) :=
    Primrec.nat_div.comp Primrec.encode (.const 2)
  refine (Primrec.ite even half (.const 0)).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    split <;> omega
  | negSucc n =>
    change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    split <;> omega

-- The nonpositive part of an integer is primitive recursive on Mathlib's interleaved codes.
private theorem primrec_int_neg_toNat : Primrec (fun z : ℤ => (-z).toNat) := by
  have even : PrimrecPred (fun z : ℤ => encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0)
  have half : Primrec (fun z : ℤ => encode z / 2) :=
    Primrec.nat_div.comp Primrec.encode (.const 2)
  refine (Primrec.ite even (.const 0) (Primrec.succ.comp half)).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (if 2 * n % 2 = 0 then 0 else 2 * n / 2 + 1) = (-(n : ℤ)).toNat
    split <;> omega
  | negSucc n =>
    change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
    split <;> omega

-- An integer given as a difference `p - q` of natural numbers is primitive recursive on codes.
private theorem primrec_int_of_sub {α : Type*} [Primcodable α] {f : α → ℤ} {p q : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (h : ∀ a, f a = (p a : ℤ) - (q a : ℤ)) : Primrec f := by
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp hq hp)
    (Primrec.nat_double.comp (Primrec.nat_sub.comp hp hq))
    (Primrec.pred.comp (Primrec.nat_double.comp (Primrec.nat_sub.comp hq hp)))).of_eq fun a => ?_
  have ha := h a
  cases hf : f a with
  | ofNat n =>
    change _ = 2 * n
    rw [hf] at ha
    change ((n : ℕ) : ℤ) = (p a : ℤ) - (q a : ℤ) at ha
    simp only [Nat.pred_eq_sub_one]
    split <;> omega
  | negSucc n =>
    change _ = 2 * n + 1
    rw [hf] at ha
    simp only [Nat.pred_eq_sub_one]
    split <;> omega

-- Integer addition is primitive recursive on Mathlib's codes.
private theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine primrec_int_of_sub
    (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst)
      (primrec_int_toNat.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_int_neg_toNat.comp Primrec.fst)
      (primrec_int_neg_toNat.comp Primrec.snd)) fun x => ?_
  have h1 := Int.toNat_sub_toNat_neg x.1
  have h2 := Int.toNat_sub_toNat_neg x.2
  push_cast
  omega

-- Integer multiplication is primitive recursive on Mathlib's codes.
private theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have pos := primrec_int_toNat
  have neg := primrec_int_neg_toNat
  refine primrec_int_of_sub
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pos.comp Primrec.fst) (pos.comp Primrec.snd))
      (Primrec.nat_mul.comp (neg.comp Primrec.fst) (neg.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pos.comp Primrec.fst) (neg.comp Primrec.snd))
      (Primrec.nat_mul.comp (neg.comp Primrec.fst) (pos.comp Primrec.snd))) fun x => ?_
  have h1 := Int.toNat_sub_toNat_neg x.1
  have h2 := Int.toNat_sub_toNat_neg x.2
  change x.1 * x.2 = _
  push_cast
  linear_combination (-((x.2.toNat : ℤ) - ((-x.2).toNat : ℤ))) * h1 - x.1 * h2

/-- **The integers as a computably presented ring.** The coding of `ℤ` by natural numbers in
which, for `a ∈ ℕ`, the code `2a` stands for `a` and the code `2a + 1` for `-a - 1` (Mathlib's
encoding of `ℤ`, `Equiv.intEquivNat`). Every natural number is a code, equality is decided by
comparing the codes, and the sum and the product of the coded integers are computed and coded
again.

Source: the ATLAS roadmap page *Hilbert's tenth problem over the integers is undecidable*, which
fixes this code convention; see [B. Poonen, *Undecidable problems: a sampler* (§2, Remark
2.2)][poonen2014undecidable] (not read; unverified), read as arXiv:1204.0299v2 (§2, Remark 2.2,
p. 2), on effective encodings. -/
def intPresentation : ComputablePresentation ℤ where
  val c := decode c
  surjective a := ⟨encode a, encodek a⟩
  computable_eq := by
    refine ⟨fun c d => Part.some (decide (c = d)), ?_, ?_⟩
    · exact Computable₂.partrec₂ (Primrec₂.to_comp (Primrec.eq.decide (α := ℕ)))
    · intro c d a b hc hd
      have hc' : c = encode a := by
        rw [Denumerable.decode_eq_ofNat ℤ c, Option.some.injEq] at hc
        rw [← hc, Denumerable.encode_ofNat]
      have hd' : d = encode b := by
        rw [Denumerable.decode_eq_ofNat ℤ d, Option.some.injEq] at hd
        rw [← hd, Denumerable.encode_ofNat]
      refine ⟨_, Part.mem_some _, ?_⟩
      rw [decide_eq_true_iff, hc', hd']
      exact encode_injective.eq_iff
  computable_add := by
    refine ⟨fun c d => Part.some
      (encode ((decode c : Option ℤ).getD 0 + (decode d : Option ℤ).getD 0)), ?_, ?_⟩
    · exact Computable₂.partrec₂ (Primrec₂.to_comp (Primrec.encode.comp (primrec_int_add.comp
        (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (.const 0))
        (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (.const 0)))))
    · intro c d a b hc hd
      refine ⟨_, Part.mem_some _, ?_⟩
      rw [hc, hd, Option.getD_some, Option.getD_some, encodek]
  computable_mul := by
    refine ⟨fun c d => Part.some
      (encode ((decode c : Option ℤ).getD 0 * (decode d : Option ℤ).getD 0)), ?_, ?_⟩
    · exact Computable₂.partrec₂ (Primrec₂.to_comp (Primrec.encode.comp (primrec_int_mul.comp
        (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (.const 0))
        (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (.const 0)))))
    · intro c d a b hc hd
      refine ⟨_, Part.mem_some _, ?_⟩
      rw [hc, hd, Option.getD_some, Option.getD_some, encodek]
  computablePred_isCode := by
    have h : ComputablePred fun _ : ℕ => True :=
      ⟨inferInstance, by simpa using Computable.const true⟩
    exact h.of_eq fun c => ⟨fun _ => ⟨_, Denumerable.decode_eq_ofNat ℤ c⟩, fun _ => trivial⟩

end Cslib.Decidability.HilbertTenth
