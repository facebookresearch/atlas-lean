/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicNumeratorTree

open MathlibExt.NumberTheory

example : ¬(3 : ℤ) ∣ (harmonic 10000).num := by rw [three_dvd_harmonic_num_iff _ (by decide)]; decide

#print axioms harmonic_num_parent
#print axioms three_dvd_harmonic_num_iff
#print axioms five_dvd_harmonic_num_iff
