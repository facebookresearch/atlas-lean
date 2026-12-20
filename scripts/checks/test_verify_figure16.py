# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Negative controls for the geometric witness, not just its file digest."""

from copy import deepcopy
from fractions import Fraction as Q
import unittest

from verify_figure16 import (
    CERTIFIED,
    FAILURES,
    InvalidCertificate,
    load,
    rational,
    verify_containment,
    verify_disks,
    verify_geometry,
    verify_strict_failure,
)


def pair(q):
    return [q.numerator, q.denominator]


class Figure16Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = load()
        cls.polys = verify_geometry(cls.data)

    def test_complete_certificate(self):
        self.assertEqual(verify_disks(self.data, self.polys), FAILURES)

    def test_increased_inner_radius_rejected(self):
        record = deepcopy(self.data["faces"][0])
        record["inner"]["radius"] = [1, 1]
        record["inner"]["radius_squared"] = [1, 1]
        with self.assertRaisesRegex(InvalidCertificate, "inner disk crosses a supporting line"):
            verify_containment(self.polys[0], record, "test face")

    def test_flipped_halfplanes_rejected_despite_same_squares(self):
        record = self.data["faces"][0]
        with self.assertRaisesRegex(InvalidCertificate, "inner center outside supporting halfplane"):
            verify_containment(self.polys[0][::-1], record, "test face")

    def test_dropped_vertex_rejected(self):
        data = deepcopy(self.data)
        data["vertices"].pop()
        with self.assertRaisesRegex(InvalidCertificate, "wrong distinct-vertex count"):
            verify_geometry(data)

    def test_altered_edge_incidence_rejected_with_all_counts_intact(self):
        data = deepcopy(self.data)
        data["faces"][0]["vertices"][1:3] = reversed(data["faces"][0]["vertices"][1:3])
        with self.assertRaisesRegex(InvalidCertificate, "edge incidence mismatch"):
            verify_geometry(data)

    def test_touching_threshold_is_not_strict(self):
        data = deepcopy(self.data)
        rec = data["faces"][0]
        r = rational(rec["inner"]["radius"])
        enlarged = CERTIFIED * r
        self.assertGreater(enlarged, rational(rec["outer"]["radius"]))
        rec["outer"]["radius"] = pair(enlarged)
        rec["outer"]["radius_squared"] = pair(enlarged**2)
        self.assertEqual(verify_containment(self.polys[0], rec, "test face"), (r, enlarged))
        with self.assertRaisesRegex(InvalidCertificate, "ratio does not certify < 163/125"):
            verify_disks(data, self.polys)

    def test_corrupted_lower_bound_weights_rejected(self):
        i = FAILURES[0]
        rec = deepcopy(self.data["faces"][i]["fails_13_over_10"])
        weight = rational(rec["inner_dual"]["weights"][0])
        rec["inner_dual"]["weights"][0] = pair(weight + Q(1, 1000))
        with self.assertRaisesRegex(InvalidCertificate, "unbalanced normals"):
            verify_strict_failure(self.polys[i], rec, "test face")


if __name__ == "__main__":
    unittest.main()
