# Scheme

The sixteen axiom-scheme names of the positive Hilbert calculi (§2.1). Each name denotes
the indicated pattern, with formula metavariables `a`, `b`, `c` and `□d := (d → d) → d`:

* `id`: `a → a`
* `proj₁`: `(a ∧ b) → a`
* `proj₂`: `(a ∧ b) → b`
* `meet`: `((a → b) ∧ (a → c)) → (a → (b ∧ c))`
* `inj₁`: `a → (a ∨ b)`
* `inj₂`: `b → (a ∨ b)`
* `join`: `((a → c) ∧ (b → c)) → ((a ∨ b) → c)`
* `distrib`: `(a ∧ (b ∨ c)) → ((a ∧ b) ∨ (a ∧ c))`
* `syll`: `((a → b) ∧ (b → c)) → (a → c)`
* `prefixing`: `(a → b) → ((c → a) → (c → b))`
* `suffix`: `(a → b) → ((b → c) → (a → c))`
* `pseudoMP`: `(a ∧ (a → b)) → b`
* `contract`: `(a → (a → b)) → (a → b)`
* `elimE`: `((a → a) → b) → b`
* `meetE`: `(□a ∧ □b) → □(a ∧ b)`
* `assertion`: `a → ((a → b) → b)`
