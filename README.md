# Period two in OEIS A176187

**309 → 618 → 1236 → 618 → …**

[OEIS A176187](https://oeis.org/A176187) asks whether periods other than 1 and 3 occur when iterating the multiplicative order of 2 modulo $2n+1$. The example above has least eventual period 2. Infinitely many starting values have that same period.

## Proof

For each of the three arrows, [the Lean proof](PeriodTwo.lean) checks that raising 2 to the proposed order gives 1 modulo the corresponding modulus. It also checks that dividing that exponent by any of its prime factors no longer gives 1. This proves minimality. The two distinct cycle values exclude eventual period 1.

For any $d\ge 4$, let $x=2^{d-1}-1$. Then $2x+1=2^d-1$, so the order of 2 is exactly $d$ since no smaller positive power can give residue 1. Thus $x>d$ maps to $d$ in one step. Starting from 618 and repeating this construction gives arbitrarily large inputs with least eventual period 2.

This leaves the conjecture of eventual periodicity for **every** input open. No historical priority is claimed. The research, proof and code were developed with OpenAI Codex.

## Reproduce

With Elan and Git installed, run these commands in this repository. The first setup downloads Lean 4.33.1 and the pinned Mathlib cache.

```sh
lake update
lake exe cache get
lake env lean PeriodTwo.lean
```

The final lines report the axioms for `example309` and `unbounded_two`. Both use only `propext`, `Classical.choice` and `Quot.sound`.

## Independent finite experiment

Run `python3 check_periods.py` with Python 3.8 or later. The script tracks each orbit until a repeated value, taking the order modulo 1 to be 1. It requires no third-party packages.

| Least eventual period | First start | Count among inputs 0 through 999,999 |
|---|---:|---:|
| 1 | 0 | 673,989 |
| 2 | 309 | 16,484 |
| 3 | 9 | 309,527 |

The counts and first occurrences are computational results. The Lean theorems establish the example and the infinite family independently of this search.
