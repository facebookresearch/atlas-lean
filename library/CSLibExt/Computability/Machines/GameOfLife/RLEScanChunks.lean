/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.Computability.Machines.GameOfLife.RLEChunks

/-! # Exact composition of literal RLE scanner certificates -/
@[expose] public section
namespace Cslib.Computability.GameOfLife.RLEScanChunks
open RLE RLEChunks

/-- A literal prefix preserves the scanner's pending count and every token. -/
inductive Prefix : List Char → ℕ → Bool → ℕ → Bool → List Token → Prop where
  | nil (n : ℕ) (digits : Bool) : Prefix [] n digits n digits []
  | digit {c : Char} {cs : List Char} {n outN : ℕ} {digits outDigits : Bool}
      {tokens : List Token} (bounds : '0' ≤ c ∧ c ≤ '9')
      (noLeadingZero : ¬(digits = false ∧ c = '0'))
      (rest : Prefix cs (10 * n + c.toNat - '0'.toNat) true outN outDigits tokens) :
      Prefix (c :: cs) n digits outN outDigits tokens
  | space {c : Char} {cs : List Char} {n outN : ℕ} {digits outDigits : Bool}
      {tokens : List Token} (notDigit : ¬('0' ≤ c ∧ c ≤ '9'))
      (white : whitespace c = true) (noPendingCount : digits = false)
      (rest : Prefix cs n digits outN outDigits tokens) :
      Prefix (c :: cs) n digits outN outDigits tokens
  | dead {cs : List Char} {n outN : ℕ} {digits outDigits : Bool} {tokens : List Token}
      (positive : 0 < (if digits then n else 1))
      (rest : Prefix cs 0 false outN outDigits tokens) :
      Prefix ('b' :: cs) n digits outN outDigits (.dead (if digits then n else 1) :: tokens)
  | live {cs : List Char} {n outN : ℕ} {digits outDigits : Bool} {tokens : List Token}
      (positive : 0 < (if digits then n else 1))
      (rest : Prefix cs 0 false outN outDigits tokens) :
      Prefix ('o' :: cs) n digits outN outDigits (.live (if digits then n else 1) :: tokens)
  | rows {cs : List Char} {n outN : ℕ} {digits outDigits : Bool} {tokens : List Token}
      (positive : 0 < (if digits then n else 1))
      (rest : Prefix cs 0 false outN outDigits tokens) :
      Prefix ('$' :: cs) n digits outN outDigits (.rows (if digits then n else 1) :: tokens)

/-- Every literal prefix composes with the original scanner without changing its tokens. -/
theorem Prefix.scan_append {chars : List Char} {n outN : ℕ} {digits outDigits : Bool}
    {tokens : List Token} (h : Prefix chars n digits outN outDigits tokens)
    (suffix : List Char) :
    scan (chars ++ suffix) n digits = (scan suffix outN outDigits).map (tokens ++ ·) := by
  induction h with
  | nil => simp
  | digit bounds noLeadingZero rest ih =>
    simpa only [List.cons_append, scan, ite_eq_left bounds,
      ite_eq_right noLeadingZero] using ih
  | space notDigit white noPendingCount rest ih =>
    simpa [scan, notDigit, white, noPendingCount] using ih
  | dead positive rest ih =>
    simp [List.cons_append, scan, whitespace, Nat.ne_of_gt positive, ih,
      Option.map_map, Function.comp_def]
  | live positive rest ih =>
    simp [List.cons_append, scan, whitespace, Nat.ne_of_gt positive, ih,
      Option.map_map, Function.comp_def]
  | rows positive rest ih =>
    simp [List.cons_append, scan, whitespace, Nat.ne_of_gt positive, ih,
      Option.map_map, Function.comp_def]

/-- Literal chunks compose while retaining every token and the exact decimal-count state. -/
theorem Prefix.append {left right : List Char} {n midN outN : ℕ}
    {digits midDigits outDigits : Bool} {leftTokens rightTokens : List Token}
    (hl : Prefix left n digits midN midDigits leftTokens)
    (hr : Prefix right midN midDigits outN outDigits rightTokens) :
    Prefix (left ++ right) n digits outN outDigits (leftTokens ++ rightTokens) := by
  induction hl with
  | nil => simpa using hr
  | digit bounds noLeadingZero rest ih => exact .digit bounds noLeadingZero (ih hr)
  | space notDigit white noPendingCount rest ih =>
    exact .space notDigit white noPendingCount (ih hr)
  | dead positive rest ih => exact .dead positive (ih hr)
  | live positive rest ih => exact .live positive (ih hr)
  | rows positive rest ih => exact .rows positive (ih hr)

/-- An exact complete literal body scans to the certified tokens and its terminator. -/
theorem Prefix.scan_stop {chars : List Char} {tokens : List Token}
    (h : Prefix chars 0 false 0 false tokens) :
    scan (chars ++ ['!']) 0 false = some (tokens ++ [.stop]) := by
  rw [h.scan_append]
  simp [scan, whitespace]

/-- Literal scanner and decoder chunks imply the original complete-body decoder equality. -/
theorem decodeBody_of_prefix {width height outX outY : ℕ} {body : String}
    {chars : List Char} {tokens : List Token} {runs : List (Run width height)}
    (literal : body.toList = chars ++ ['!'])
    (lexed : Prefix chars 0 false 0 false tokens)
    (decoded : RLEChunks.Prefix width height tokens 0 0 outX outY runs) :
    decodeBody width height body = some runs := by
  simp only [decodeBody, literal, lexed.scan_stop]
  exact decoded.decodeAt_stop

end Cslib.Computability.GameOfLife.RLEScanChunks
