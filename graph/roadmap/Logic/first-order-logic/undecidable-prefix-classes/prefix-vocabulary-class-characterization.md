# Prefix decomposition and coded satisfiability

A sentence belongs to a class precisely when it is an allowed finite quantifier prefix applied to a
quantifier-free matrix, whose distinct relation and function symbols satisfy the bounds at every
arity and whose equality atoms are permitted. Over `prefixVocabularyLanguage`, with natural-numbered
relation and function symbols at each arity, satisfiability in the class is decidable exactly when a
multi-stack machine decides a predicate on natural numbers that accepts each class member's
structural code exactly when that sentence is satisfiable. No correctness condition is imposed on
other inputs. Starred blocks may be empty, an unrestricted prefix accepts every word, and an
infinite vocabulary bound imposes no restriction. Arity zero is specified separately from the
conventional lists indexed by positive arities.

## Sources

- Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997, pp. 6–8, Definition 1.3.1, doi:10.1007/978-3-642-59207-2; Grädel, *Decidable fragments of first-order and fixed-point logic*, slide “Prefix-vocabulary classes”.
