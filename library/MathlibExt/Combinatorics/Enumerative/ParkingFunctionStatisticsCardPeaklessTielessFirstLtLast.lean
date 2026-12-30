/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionEnds
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardValleylessTielessParkingFunction
public import MathlibExt.Combinatorics.FineNumber

/-!
# Peakless-tieless parking functions with first entry below the last

`MetaMathlibExt.card_peakless_tieless_first_lt_last` counts the peakless-tieless parking
functions of length `n + 1` whose first entry is below the last by the Fine number `F(n + 1)`.
It is proved in the module `ParkingFunctionStatisticsCardValleylessTielessParkingFunction` of
this folder, where it shares the endpoint counts used for valleyless-tieless parking functions.
This module re-exports it.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 41.
-/
