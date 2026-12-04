import LeanWorkspace.Proofs.O2M4.Defs

open Matrix
open scoped BigOperators

namespace O2M4

/-- PauliProduct: 先作用 q 再作用 p 的 Pauli 乘法，采用 Z 在 X 左边的约定。 -/
def PauliProduct_stmt : Prop :=
  ∀ {n : ℕ} (p q : O2.Bits n × O2.Bits n) (a b : ZMod 4) (s : O2.Ket ℂ n), O2.pauli p.1 p.2 a (O2.pauli q.1 q.2 b s) =
  O2.pauli (p.1 + q.1) (p.2 + q.2)
    (a + b + 2 * ((dotProduct q.2 p.1).val : ZMod 4)) s

/-- GenCriterion: 能固定非零 ket 的 n 个独立 Pauli 标签生成定义所需的整个 n 维子空间。 -/
def GenCriterion_stmt : Prop :=
  ∀ {n : ℕ} (s : O2.Ket ℂ n) (hs : s ≠ 0) (labels : Fin n → O2.Bits n × O2.Bits n) (phase : Fin n → ZMod 4) (hind : LinearIndependent (ZMod 2) labels) (hfix : ∀ j, O2.pauli (labels j).1 (labels j).2 (phase j) s = s), O2.IsStab s

/-- Gen0: 计算证书。带相位 GHZ ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen0_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 0) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 0

/-- Gen1: 计算证书。均匀偶宇称 ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen1_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 1) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 1

/-- Gen2: 计算证书。完全图 CZ 作用后的偶宇称 ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen2_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 2) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 2

/-- Gen3: 计算证书。带相位 GHZ ket 在第 0 比特上经 SX 作用后的 ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen3_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 3) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 3

/-- Gen4: 计算证书。均匀偶宇称 ket 在第 0 比特上经 SX 作用后的 ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen4_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 4) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 4

/-- Gen5: 计算证书。完全图 CZ 作用后的偶宇称 ket 在第 0 比特上经 SX 作用后的 ket 有六个独立的固定 Pauli 生成元，并有一个非零坐标。 -/
def Gen5_stmt : Prop :=
  ∃ (labels : Fin 6 → O2.Bits 6 × O2.Bits 6) (phase : Fin 6 → ZMod 4) (sample : O2.Bits 6),
  LinearIndependent (ZMod 2) labels ∧
  qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 sample ≠ 0 ∧
  ∀ g : Fin 6,
    O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) (labels g) (phase g)
      (qpgAtoms (⟨0, 1⟩ : GaussianInt) 5) = qpgAtoms (⟨0, 1⟩ : GaussianInt) 5

/-- PauliCast: 高斯整数环上的固定 Pauli 等式经逐坐标嵌入，给出同标签和相位的复数固定等式。 -/
def PauliCast_stmt : Prop :=
  ∀ {n : ℕ} (p : O2.Bits n × O2.Bits n) (a : ZMod 4) (s : O2.Ket GaussianInt n) (h : O2M2.pauliLinear (⟨0, 1⟩ : GaussianInt) p a s = s), O2.pauli p.1 p.2 a (fun x => (s x : ℂ)) = (fun x => (s x : ℂ))

/-- MapAmplitudes: 高斯整数嵌入复数后保持 QPG ket 与魔态宇称列的振幅。 -/
def MapAmplitudes_stmt : Prop :=
  (∀ (j : Fin 6) (x : O2.Bits 6), (qpgAtoms (⟨0, 1⟩ : GaussianInt) j x : ℂ) = qpgAtoms Complex.I j x) ∧
  (∀ (b : Fin 2) (x : O2.Bits 6),
    (O2.parityKet (⟨0, 1⟩ : GaussianInt) b x : ℂ) = O2.parityKet Complex.I b x)

/-- EvenCoords: 计算证书。将 QPG 偶宇称分解乘以 2 后，逐坐标核对高斯整数等式。 -/
def EvenCoords_stmt : Prop :=
  ∀ x : O2.Bits 6, 2 * O2.parityKet (⟨0, 1⟩ : GaussianInt) 0 x =
  4 * qpgAtoms (⟨0, 1⟩ : GaussianInt) 0 x +
  ((⟨0, 1⟩ : GaussianInt) - 1) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 1 x +
  (-1 - (⟨0, 1⟩ : GaussianInt)) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 2 x

/-- OddCoords: 计算证书。SX 把偶宇称列变成 i 乘奇宇称列，对三个偶原子同时应用它即可得到奇宇称坐标等式。 -/
def OddCoords_stmt : Prop :=
  ∀ x : O2.Bits 6, 2 * (⟨0, 1⟩ : GaussianInt) * O2.parityKet (⟨0, 1⟩ : GaussianInt) 1 x =
  4 * qpgAtoms (⟨0, 1⟩ : GaussianInt) 3 x +
  ((⟨0, 1⟩ : GaussianInt) - 1) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 4 x +
  (-1 - (⟨0, 1⟩ : GaussianInt)) * qpgAtoms (⟨0, 1⟩ : GaussianInt) 5 x

/-- MagicExpansion: QPG 的六列坐标证书给出归一化 T⊗6 的复系数展开。 -/
def MagicExpansion_stmt : Prop :=
  ∃ c : Fin 6 → ℂ, (∑ j, c j • qpgAtoms Complex.I j) = O2.magic 6

/-- BasisAtom: 计算基的单点 ket 是稳定子态，既可补零系数项也可构造有限覆盖。 -/
def BasisAtom_stmt : Prop :=
  ∀ {n : ℕ} (x : O2.Bits n), O2.IsStab (Pi.basisFun ℂ (O2.Bits n) x)

/-- SliceStab: 末位 ⟨0| 后选择把稳定子态送到零或少一个比特的稳定子态。 -/
def SliceStab_stmt : Prop :=
  ∀ {n : ℕ} (s : O2.Ket ℂ (n + 1)) (hs : O2.IsStab s), lastZero s = 0 ∨ O2.IsStab (lastZero s)

/-- SliceMagic: 末位 ⟨0| 对魔态张量幂的作用恰为乘以非零常数 1/√2。 -/
def SliceMagic_stmt : Prop :=
  ∀ (n : ℕ), (O2.invSqrtTwo : ℂ) ≠ 0 ∧ lastZero (O2.magic (n + 1)) = (O2.invSqrtTwo : ℂ) • O2.magic n

/-- ProjectCover: 若线性映射逐原子保持稳定子态或产生零，映射保持覆盖项数上界。 -/
def ProjectCover_stmt : Prop :=
  ∀ {m n k : ℕ} (L : O2.Ket ℂ m →ₗ[ℂ] O2.Ket ℂ n) (hL : ∀ s, O2.IsStab s → L s = 0 ∨ O2.IsStab (L s)) (filler : O2.Ket ℂ n) (hfiller : O2.IsStab filler) (s : O2.Ket ℂ m) (hs : O2.StabCover s k), O2.StabCover (L s) k

/-- CoverUpper: 任一有限 Pauli 覆盖给出稳定子秩上界。 -/
def CoverUpper_stmt : Prop :=
  ∀ {n k : ℕ} (s : O2.Ket ℂ n) (hs : O2.StabCover s k), O2.stabRank s ≤ k

/-- CoverSucc: 删除魔态的末位后，仍可用同样多的稳定子原子覆盖。 -/
def CoverSucc_stmt : Prop :=
  ∀ {n k : ℕ} (h : O2.StabCover (O2.magic (n + 1)) k), O2.StabCover (O2.magic n) k

/-- MinCover: 计算基提供有限覆盖，因此自然数下确界由一个覆盖实现。 -/
def MinCover_stmt : Prop :=
  ∀ {n : ℕ} (s : O2.Ket ℂ n), O2.StabCover s (O2.stabRank s)

/-- RankMono: 魔态张量幂的精确稳定子秩随比特数单调不减。 -/
def RankMono_stmt : Prop :=
  ∀ (n : ℕ), O2.stabRank (O2.magic n) ≤ O2.stabRank (O2.magic (n + 1))

/-- Cover6: QPG 的六项计算证书组成一个满足 Pauli 群定义的六比特稳定子覆盖。 -/
def Cover6_stmt : Prop :=
  O2.StabCover (O2.magic 6) 6

/-- Root: 在 Pauli 群定义下，五比特和六比特魔态的精确稳定子秩均为 6。 -/
def Root_stmt : Prop :=
  O2.stabRank (O2.magic 5) = 6 ∧ O2.stabRank (O2.magic 6) = 6

end O2M4
