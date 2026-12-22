# Ordinary one-head path counts determine all first-contact counts site by site

For fixed initial cells, the product of the two endpoint kernels splits into safe
pairs and disjoint first-contact terms. Each such term multiplies its first count by
the two unrestricted suffix kernels, both starting at the observed clock and cell.
On the diagonal the safe part vanishes and the same-clock suffix is the identity.
Consequently subtracting all strictly earlier first-contact contributions recovers
the current first count, including at time zero.

## Sources

- J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December 2018, Lecture 6, §6.6, multiple heads and tapes, pp. 11–12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture supplies the tape-head model. The counting identity is local. Proved here.
