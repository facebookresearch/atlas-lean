# Reg Poly

The polynomial over `F₂` held by an `r`-bit reflected register `c`: bit `i` of `c`, for `i < r`, is the
coefficient of `X^(r - 1 - i)`. Bit 0 is the coefficient of `X^(r - 1)`, the highest fixed-width slot, and the other `r - 1` bits are
the register `c / 2` of width `r - 1`.
