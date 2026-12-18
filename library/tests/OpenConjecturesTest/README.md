# OpenConjecturesTest

Tests and diagnostics for [`OpenConjectures`](../../OpenConjectures/README.md): for example, that a
conjecture elaborates to the intended proposition, or that a helper behaves as stated on small
cases. It may import `OpenConjectures` and what that library may import, and no other library imports
it. Like the other test libraries it holds no proof holes or custom axioms, and it never proves or
assumes a conjecture.
