# Last Color NRA

For `c = red` or `c = blue`, the automaton for `lastColorLang c`: skip prefix letters, store
the atom of a prefix letter of label `c`, then read prefix letters with other atoms, and accept on
a query with the stored atom.
