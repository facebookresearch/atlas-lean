# Exists finset left Quotient

For a `NominalNFA` (which has finitely many initial states and finitely many successors per
state and letter), every left quotient of its accepted language is a finite union of single-state
accepted languages `C.toNFA.acceptsFrom {q}`.
