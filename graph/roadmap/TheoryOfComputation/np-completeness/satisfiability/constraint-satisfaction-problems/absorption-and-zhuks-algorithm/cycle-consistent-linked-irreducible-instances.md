# Polynomial-time enforcement of cycle-consistency and irreducibility

This is the wanted formulation of Zhuk's preprocessing claim.

Fix a finite relational template with nonempty carrier and relations of positive arity.
Fix an idempotent weak near-unanimity operation of arity at least three on the carrier
that preserves every template relation. The target is a polynomial-time map taking an
instance to a Boolean flag and an output instance, with the following guarantees.

The input must be a well-formed instance over the template. Its variable list has no
repetitions, every variable has a listed domain, and every constraint scope uses only
listed variables. Each listed tuple has the length of its scope and takes its values
in the corresponding domains. Each variable's domain is a nonempty subset of the
carrier, closed under the fixed operation. For each input constraint, its tuple list
must equal the result of filtering the tuple list of some template relation of the
same arity as its scope by the corresponding input domains.

If the flag is `true`, the input has no solution. If the flag is `false`, even on an
unsatisfiable input, the output must be well formed with nonempty variable domains.
It keeps the variable list and the number of listed domains and replaces each variable's
domain by a subset. Its constraint list must equal the list obtained by taking the input
constraints in order, keeping each scope and filtering its tuple list by the new domains.
The output in this case must be cycle-consistent and irreducible and have exactly the
same full solutions as the input. In the irreducibility condition, each projected scope
lists each chosen variable once.

Both filters keep exactly the tuples whose entries lie in the domains of the respective
scope variables. Equality is ordered list equality: filtering preserves the order and
multiplicity of the surviving tuples.

Time is measured using the canonical binary encodings of natural numbers, lists,
pairs and Booleans.

## Sources

- [D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (arXiv:1704.01914v11, 2020, §3, §§3.1, 3.6, 4.1, 4.4 and 5.2, Lemmas 5.2–5.4 and Corollary 5.2.1)](<https://arxiv.org/abs/1704.01914v11>).
- [D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (Journal of the ACM 67(5), 2020)](<https://doi.org/10.1145/3402029>) (not read; unverified).
- [D. Zhuk, *A Proof of CSP Dichotomy Conjecture* (FOCS 2017, pp. 331–342)](<https://dblp.org/rec/conf/focs/Zhuk17>) (not read; unverified).
