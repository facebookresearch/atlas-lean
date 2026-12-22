# Remainder tracker for big-endian bits

Its initial state and sole accepting state
are zero in `ZMod m`. A transition doubles the old residue and adds the incoming bit.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives the one-bit remainder update at modulus five. The machine on residues for a general modulus is defined here.
