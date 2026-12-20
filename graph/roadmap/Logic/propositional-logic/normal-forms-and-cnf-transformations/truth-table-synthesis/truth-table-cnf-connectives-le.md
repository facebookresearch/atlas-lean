# Connective bound in conjunctive normal form

For any Boolean function of $n$ inputs,
the conjunction of its false-row clauses uses at most $n2^n$ binary conjunctions and
disjunctions. A list of $k$ subformulas requires $\max\{k-1,0\}$ binary connectives to join;
negative literal signs and the two empty Boolean constants are not charged.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The proof rejects each false input row by one clause and bounds the number of binary conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The stated count is proved here with binary connectives, free signs and empty constants, explicitly covering $n=0$.
