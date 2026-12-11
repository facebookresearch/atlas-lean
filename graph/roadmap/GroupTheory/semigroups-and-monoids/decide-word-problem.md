# Decidable word problem

For a deterministic synchronous table whose states and
alphabet have finite enumerations and decidable equality, two lists of states can be tested for
equality of their composed actions on all finite words, including equality of where they are
undefined. Products act with the rightmost state first; the empty list acts as the identity.
The algorithm searches for a bisimulation between the finite cascades for the two lists. This
includes the complete case of Pierre Gillibert, §1 of *The finiteness problem for automaton
semigroups is undecidable*, https://doi.org/10.1142/S0218196714500015.
