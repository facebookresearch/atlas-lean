# Orbit-finite algebra recognition of atom languages

An *orbit-finite algebra* consists of an orbit-finite universe $U$ and a finite family of finitely supported operations $f_i:U^{n_i}\to U$ of finite arities $n_i$. Terms are finite trees whose internal nodes are these operations and whose leaves are variables or constant operations.

For an input alphabet $A\subseteq U$, distinguished values $\mathsf{true},\mathsf{false}\in U$, and a term $t_n$ whose variables are ordered $x_1,\ldots,x_n$, define $t_n[w]$ for $w=w_1\cdots w_n\in A^n$ as the value of $t_n$ under the valuation $x_i\mapsto w_i$. The algebra *recognizes* a language $L\subseteq A^*$ when for every input length $n$ there is such a term $t_n$ for which $t_n[w]=\mathsf{true}$ exactly when $w\in L$ and $t_n[w]=\mathsf{false}$ otherwise. The recognizing terms may depend on $n$, so this is nonuniform recognition.

## Depends on

- [Orbit Finite](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Supporting set of atoms for an element](../../../ComputerScience/programming-language-semantics/nominal-sets/supports.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, B. Klin, S. Lasota and S. Toruńczyk, “Turing Machines with Atoms”, *LICS 2013*, [doi:10.1109/LICS.2013.24](https://doi.org/10.1109/LICS.2013.24), §III-B, “Algebras as a model of local computation”.
