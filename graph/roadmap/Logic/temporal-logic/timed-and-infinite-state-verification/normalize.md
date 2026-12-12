# Normalize

Normalize a list to rules pushing at most two symbols without changing the stack alphabet.
Longer pushes are split using fresh controls indexed by `Fin (freshCount rs)`. The result is in
reverse emission order and preserves duplicate input occurrences.
