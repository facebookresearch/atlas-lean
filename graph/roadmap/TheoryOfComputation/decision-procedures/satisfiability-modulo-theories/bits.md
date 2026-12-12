# Bit-blasting of a term

`BVTerm.bits t j` is the proposition for bit `j` of `t`:
variable bits are distinct propositional variables (`bit (i * w + j)`), constants are
truth or falsum according to their value, addition uses the ripple-carry adder
(`rippleCarry`), and bitwise operations act pointwise.
