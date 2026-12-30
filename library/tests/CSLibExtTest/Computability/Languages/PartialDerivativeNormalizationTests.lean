/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.PartialDerivativeNormalization

open RegularExpression

-- Split the left factor's sum, dropping zero and retaining each summand once.
example : pset ((char 'a' + 0 + char 'b' + char 'a') * char 'c') =
    {char 'a' * char 'c', char 'b' * char 'c'} := by decide

-- Leave right factors and the body of a star intact.
example : pset (char 'a' * (char 'b' + char 'c')) = {char 'a' * (char 'b' + char 'c')} := by
  decide

example : pset (star (0 + char 'a')) = {star (0 + char 'a')} := by decide

-- A nullable left factor lets both branches contribute partial derivatives.
example : pset (((1 + char 'a') * char 'a').deriv 'a') = {1 * char 'a', 1} := by decide
