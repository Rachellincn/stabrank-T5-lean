# Exact stabilizer rank of five and six T states (Lean 4)

This repository contains a machine-checked proof of

```
χ(|T⟩^⊗3) = 3,  χ(|T⟩^⊗4) = 4,  χ(|T⟩^⊗5) = χ(|T⟩^⊗6) = 6,
```

where |T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2 and χ is the exact stabilizer rank. It accompanies the paper

> G. Xiang, Z.-F. Gao, Z.-Y. Lu, *The exact stabilizer rank of five and six T states is six: a machine-checked proof* (2026).

## Main theorems

```lean
theorem O2.stabilizer_ranks_T3_T4 :
    O2.stabRank (O2.magic 3) = 3 ∧ O2.stabRank (O2.magic 4) = 4

theorem O2M4.stabRank_T5_T6_eq_6 :
    O2.stabRank (O2.magic 5) = 6 ∧ O2.stabRank (O2.magic 6) = 6
```

**What must be trusted.** Only the 84-line definitions file
[`LeanWorkspace/Proofs/O2/Defs.lean`](LeanWorkspace/Proofs/O2/Defs.lean)
(sha256 `2a97a0e68e60a09267b7c9914b7333e8cf10a1ea7bdf3c79f9465b4c1ebd6b12`), plus Lean and Mathlib.
It defines Pauli operators acting on `Fin n → ZMod 2 → ℂ`, a stabilizer vector (a nonzero vector fixed,
up to a phase, by an n-dimensional space of Pauli labels), `stabRank` as the least size of a
stabilizer cover, and `magic n` as the coordinate vector of |T⟩^⊗n.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `native_decide` and
`sorry` are not used anywhere: every finite certificate is checked by kernel reduction.

## Layout

| Directory | Result | Files | Lines |
|---|---|---|---|
| `LeanWorkspace/Proofs/O2`   | definitions, normal form, transfer to F₆₅₅₃₇; χ(T⊗3)=3, χ(T⊗4)=4 | 37 | 3,201 |
| `LeanWorkspace/Proofs/O2M2` | χ(T⊗5) ≥ 5 | 37 | 172,214 |
| `LeanWorkspace/Proofs/O2M3` | χ(T⊗5) ≥ 6 | 37 | 57,354 |
| `LeanWorkspace/Proofs/O2M4` | upper bound (Qassim–Pashayan–Gosset), monotonicity, χ(T⊗5)=χ(T⊗6)=6 | 25 | 880 |

Each directory has a `Stmts.lean` with the frozen statement of every lemma; each other file proves one of
them. `generators/` holds the Python programs that produced the certificate data embedded in the
computational modules. They are not needed for checking: the Lean kernel re-verifies the data.

## Checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.37.0-rc1`
is selected by `lean-toolchain`) and Python 3.

```bash
lake exe cache get          # download Mathlib (pinned in lake-manifest.json)
python3 scripts/check.py    # compile all 136 modules in dependency order, then run Check.lean
```

Do **not** use `lake build` for this library: on this deep import chain the build tool overflows its own
thread stack. `scripts/check.py` instead compiles each module with
`lake env lean --tstack=4194304` (and `ulimit -s unlimited`), running independent modules in parallel
(`-j` sets the number of jobs). The largest certificate modules need several GB of memory each.

## How this was produced

The research was carried out by AI models. Claude Fable 5.2 (Anthropic) selected the problem and designed
the proof strategy and lemma decomposition. GPT-6.2-sol (OpenAI), running as a Codex agent, wrote the
certificate generators and all Lean proofs, one lemma per fresh session against frozen statements. The
authors built the pipeline, checked the definitions and main statements, and re-ran the kernel check.

## License

MIT, see [LICENSE](LICENSE).
