# Each layer of a nonzero principal ideal in a domain is a copy of the quotient

Let $I$ be a nonzero principal ideal of a commutative integral domain $R$, and let $n$ be a natural number. Choosing a generator $a$ of $I$ gives an $R$-linear equivalence from $R/I$ to the module $I^n/I I^n$, sending the class of $x\in R$ to the class of $a^nx$. The denominator denotes the submodule obtained by multiplying $I^n$ by $I$.

## Idea

For a prime integer $p$, multiplication by $p^n$ places one residue digit at position $n$. Reducing modulo the next power forgets all higher digits, leaving one copy of the residues modulo $p$.

## Statements

- [Multiplication by a generator to a power (`Ideal.quotEquivPowQuotPowSucc`)](multiplication-by-a-generator-to-a-power.md)
