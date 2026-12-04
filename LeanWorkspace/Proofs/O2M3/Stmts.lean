import LeanWorkspace.Proofs.O2M3.Defs

open O2 Matrix
open scoped BigOperators

namespace O2M3

/-- Det: Leibniz 展开给出复模 ≤ k!。高斯范数为复模平方，故非零行列式的范数介于 1 和 14400。若其像为零，写行列式为 a+bi 后有 a+256b=0，乘 a−256b 得范数被 65537 整除。 -/
def Det_stmt : Prop :=
  ∀ {k : ℕ} (hk : k ≤ 5) (A : Matrix (Fin k) (Fin k) GaussianInt) (hunit : ∀ row col, ‖(A row col : ℂ)‖ ≤ 1) (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (hnz : A.det ≠ 0), ρ A.det ≠ 0

/-- Pivot: 列独立，故各计算基坐标所给的行向量张成 K^k。选出 k 个独立的原行，得到可逆子式。k=0 时行列式为 1。 -/
def Pivot_stmt : Prop :=
  ∀ {K : Type} [Field K] {n k : ℕ} (atoms : Fin k → O2.Ket K n) (hi : LinearIndependent K atoms), ∃ rows : Fin k → O2.Bits n, (Matrix.of fun (j : Fin k) (l : Fin k) => atoms l (rows j)).det ≠ 0

/-- Cramer: 用枢轴矩阵的伴随矩阵在高斯整数里构造分子系数。在复数域证明每一行的分母消去恒等式，利用高斯整数嵌入的单射性下降，再模 p 后除以枢轴行列式。 -/
def Cramer_stmt : Prop :=
  ∀ {n k : ℕ} (g : Fin k → O2.Ket GaussianInt n) (column : O2.Ket GaussianInt n) (rows : Fin k → O2.Bits n) (ρ : GaussianInt →+* F) (hnz : ρ (Matrix.of fun (j : Fin k) (l : Fin k) => g l (rows j)).det ≠ 0) (hspan : (fun x => (column x : ℂ)) ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))), (fun x => ρ (column x)) ∈ Submodule.span F (Set.range (fun j x => ρ (g j x)))

/-- Reduction: 从原 k 列选取复线性无关子族，仍张成原列空间。二次相位坐标皆为零或 i 的幂。模 p 后其枢轴子式保持非零，应用 Cramer。若全族原本独立，可直接使用全族的非零子式得到模 p 独立。 -/
def Reduction_stmt : Prop :=
  ∀ {n k : ℕ} (hk : k ≤ 5) (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (g : Fin k → O2.Ket GaussianInt n) (hg : ∀ j, O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) (columns : Fin 2 → O2.Ket GaussianInt n) (hspan : ∀ b, (fun x => (columns b x : ℂ)) ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ)))), (∀ b, (fun x => ρ (columns b x)) ∈ Submodule.span F (Set.range (fun j x => ρ (g j x)))) ∧
  (LinearIndependent ℂ (fun j x => (g j x : ℂ)) → LinearIndependent F (fun j x => ρ (g j x)))

/-- Prune: 删去被杀掉的一列。其余各列像为零或为允许向量的倍数，取其代表的有限像集。该集合大小至多是删除后的原集合大小。 -/
def Prune_stmt : Prop :=
  ∀ {K : Type} [Field K] {n m k : ℕ} (L : O2.Ket K n →ₗ[K] O2.Ket K m) (pool : Set (O2.Ket K m)) (columns : Fin 2 → O2.Ket K n) (atoms : Finset (O2.Ket K n)) (hcard : atoms.card ≤ k + 1) (hspan : ∀ b, columns b ∈ Submodule.span K (↑atoms : Set (O2.Ket K n))) (chosen : O2.Ket K n) (hchosen : chosen ∈ atoms) (hkill : L chosen = 0) (himage : ∀ u ∈ atoms, L u = 0 ∨ ∃ v ∈ pool, ∃ scale : K, L u = scale • v), Covered pool (L ∘ columns) k

/-- ComplexCut: 先用 O2M2.pauli_negative_projection_is_stabilizer_or_zero。用换位把当前枢轴移到首位，按 succAbove 的次序重排行。用 O2M2.local_clifford_preserves_stabilizer 的零 flips 情形，再用 O2M2.affine_slice_is_stabilizer_or_zero。 -/
def ComplexCut_stmt : Prop :=
  ∀ {n : ℕ} (cut : Cut n) (hcut : HermitianPauli cut.label) (u : O2.Ket ℂ (n + 1)) (hu : O2.IsStab u), negativeBranch Complex.I cut u = 0 ∨ O2.IsStab (negativeBranch Complex.I cut u)

/-- FiniteCut: 用同一二次图把 u 提升为高斯整数 ket。用 O2.ring_map_chart_and_parity_quotient、O2.quadratic_normal_form_is_stab 与复分支闭包。若复分支非零，用 O2.stab_has_quadratic_normal_form 取 v。v 在它的仿射基点处等于一，因此倍数等于分支在该点的高斯整数坐标。将等式经单射下降再模 p。素数和归约用 O2.fermat_prime_gaussian_reduction。 -/
def FiniteCut_stmt : Prop :=
  ∀ {n : ℕ} (cut : Cut n) (hcut : HermitianPauli cut.label) (u : O2.Ket F (n + 1)) (hu : u ∈ quadraticRays (n + 1)), negativeBranch 256 cut u = 0 ∨ ∃ v ∈ quadraticRays n, ∃ scale : F, negativeBranch 256 cut u = scale • v

/-- Orbit: O2M2.admissible_signed_pauli_has_representative 的通法。排列使 X/Y 位在前，纯 Z 位在后。对 Y 位施加 C′ 变成 X，若有纯 Z 位可借 C′ 调整符号。b=0 时符号由 phase+Y 数确定。坐标约定及共轭等式复用 O2M2.local_clifford_conjugates_pauli。 -/
def Orbit_stmt : Prop :=
  ∀ (label : SignedPauli 5) (hlabel : BadPauli label), ∃ (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5) (kind : Fin 9),
  O2M2.conjugated perm flips label.1 label.2 = (canonicalCut kind).label

/-- ReflectFix: 两侧在每个坐标只取 0 或四个单位相位，模 p 在该五元集合上单射。用 O2.ring_map_chart_and_parity_quotient 的同一二次坐标取值公式，并用 O2M2.pauliLinear 展开。 -/
def ReflectFix_stmt : Prop :=
  ∀ {n : ℕ} (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (g : O2.Ket GaussianInt n) (hg : O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) g) (label : SignedPauli n) (hfix : O2M2.pauliLinear 256 label.1 label.2 (fun x => ρ (g x)) = fun x => ρ (g x)), O2M2.pauliLinear Complex.I label.1 label.2 (fun x => (g x : ℂ)) = fun x => (g x : ℂ)

/-- FiveData: O2M2.stabRank_T5_ge_5 使秩恰等于 5。用 O2M2.rank_lower_bound_iff_no_four_atom_cover 的有限上界/填充思路，计算基提供有限覆盖，因而 sInf 取到。用 O2.pauli_cover_gives_gaussian_plane_cover。若规范化后依赖，删一列并用 O2.quadratic_normal_form_is_stab、O2.ring_map_chart_and_parity_quotient 和 O2.magic_parity_expansion 得至多四列覆盖，与 O2M2.five_qubit_no_small -/
def FiveData_stmt : Prop :=
  ∀ (h : O2.stabRank (O2.magic 5) < 6), ∃ g : Fin 5 → O2.Ket GaussianInt 5,
  (∀ j, O2.IsQuadraticKet (⟨0, 1⟩ : GaussianInt) (g j)) ∧
  LinearIndependent ℂ (fun j x => (g j x : ℂ)) ∧
  (∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range (fun j x => (g j x : ℂ))))

/-- AnchorSpan: 取覆盖原子张成 V。在 V 除以两列张成平面后，从原子商像中选基并提升成 r 个锚。W=V，且原原子已在 pool ∩ W 内。 -/
def AnchorSpan_stmt : Prop :=
  ∀ {K : Type} [Field K] {n k : ℕ} (pool : Set (O2.Ket K n)) (columns : Fin 2 → O2.Ket K n) (hcols : LinearIndependent K columns) (atoms : Finset (O2.Ket K n)) (hcard : atoms.card ≤ k) (hpool : (↑atoms : Set (O2.Ket K n)) ⊆ pool) (hspan : ∀ b, columns b ∈ Submodule.span K (↑atoms : Set (O2.Ket K n))), ∃ (r : ℕ) (anchors : Fin r → O2.Ket K n),
  2 + r ≤ k ∧ (∀ j, anchors j ∈ atoms) ∧
  let W := Submodule.span K (Set.range columns ∪ Set.range anchors)
  W = Submodule.span K (↑atoms : Set (O2.Ket K n)) ∧
  Module.finrank K W = 2 + r ∧ Submodule.span K (pool ∩ (W : Set (O2.Ket K n))) = W

/-- Branch0: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (1, 1, 1)。原生精确复算给出 436 个二级排除测量，余下 32 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch0_stmt : Prop :=
  let cols := branchColumns (256 : F) (0 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch1: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (1, 3, 1)。原生精确复算给出 436 个二级排除测量，余下 32 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch1_stmt : Prop :=
  let cols := branchColumns (256 : F) (1 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch2: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (2, 0, -1)。原生精确复算给出 442 个二级排除测量，余下 0 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch2_stmt : Prop :=
  let cols := branchColumns (256 : F) (2 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch3: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (2, 1, 1)。原生精确复算给出 442 个二级排除测量，余下 0 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch3_stmt : Prop :=
  let cols := branchColumns (256 : F) (3 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch4: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (2, 2, 1)。原生精确复算给出 417 个二级排除测量，余下 24 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch4_stmt : Prop :=
  let cols := branchColumns (256 : F) (4 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch5: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (2, 3, 1)。原生精确复算给出 405 个二级排除测量，余下 40 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch5_stmt : Prop :=
  let cols := branchColumns (256 : F) (5 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch6: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (3, 1, 1)。原生精确复算给出 434 个二级排除测量，余下 32 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch6_stmt : Prop :=
  let cols := branchColumns (256 : F) (6 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch7: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (4, 0, -1)。原生精确复算给出 404 个二级排除测量，余下 24 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch7_stmt : Prop :=
  let cols := branchColumns (256 : F) (7 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- Branch8: 计算节点。标准分支 (X 权重, 纯 Z 权重, 符号) = (4, 1, 1)。原生精确复算给出 418 个二级排除测量，余下 33 条四比特射线。二级测量选 shift 支持的首位并令它为零。shift 为零时选 mask 首位并解出负特征值的仿射方程。可复用 O2M2.quotientPair 和 O2M2.atlas_contains_quadratic_representatives，并参考 O2M2.sorted_certificate_limits_fibers 的排序验证方法。 -/
def Branch8_stmt : Prop :=
  let cols := branchColumns (256 : F) (8 : Fin 9)
∃ cuts : Finset (Cut 3),
  (∀ cut ∈ cuts, HermitianPauli cut.label ∧
    ¬ Covered (quadraticRays 3) (negativeBranch 256 cut ∘ cols) 3) ∧
  ¬ Covered {u ∈ quadraticRays 4 | ∀ cut ∈ cuts,
    O2M2.pauliLinear 256 cut.label.1 cut.label.2 u ≠ u} cols 4

/-- BranchNoFour: 应用对应二级剪枝证书。若覆盖中有被某二级 Pauli 固定的原子，剪去该项后投影得到至多三项覆盖，矛盾。其余情形直接落入证书已经排除的允许集合。复用 O2M2.pauliLinear。 -/
def BranchNoFour_stmt : Prop :=
  ∀ (kind : Fin 9), ¬ Covered (quadraticRays 4) (branchColumns (256 : F) kind) 4

/-- AvoidBad: 按 O2M2.move_stabilizer_cover_to_canonical_branch 搬运五列。用 O2M2.local_clifford_preserves_stabilizer、O2M2.local_clifford_preserves_magic_plane 和 O2M2.local_clifford_conjugates_pauli。标准化后剪去固定列。用 O2.stab_has_quadratic_normal_form 把其余非零分支列换为带缩放的高斯坐标，把目标列写成 branchColumns 的高斯整数版。O2.fermat_prime_gaussian_redu -/
def AvoidBad_stmt : Prop :=
  ∀ (atoms : Fin 5 → O2.Ket ℂ 5) (hs : ∀ j, O2.IsStab (atoms j)) (hspan : ∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range atoms)) (j : Fin 5) (label : SignedPauli 5) (hlabel : BadPauli label), O2M2.pauliLinear Complex.I label.1 label.2 (atoms j) ≠ atoms j

/-- FilterLow: 计算节点。按 d=0,1,2,3 及 342 个二元线性子空间拆块。独立去重后的射线数为 359,136。用 O2.quadraticKet 的仿射支撑与相位表示。对每个代表提供保留轨道见证或一个坏 Pauli 固定见证。系统图换基可复用 O2M2.symmetric_polarization，并参考 O2M2.atlas_contains_quadratic_representatives 的完备性验证。 -/
def FilterLow_stmt : Prop :=
  ∀ (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card ≤ 8), u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u

/-- FilterFour: 计算节点。按 31 个线性超平面拆块。独立去重后的射线数为 1,015,808。用 O2.quadraticKet 的仿射支撑与相位表示。对每个代表提供保留轨道见证或一个坏 Pauli 固定见证。系统图换基可复用 O2M2.symmetric_polarization，并参考 O2M2.atlas_contains_quadratic_representatives 的完备性验证。 -/
def FilterFour_stmt : Prop :=
  ∀ (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card = 16), u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u

/-- FilterFive: 计算节点。全支撑，按二次相位的极化矩阵高位拆块。独立去重后的射线数为 1,048,576。用 O2.quadraticKet 的仿射支撑与相位表示。对每个代表提供保留轨道见证或一个坏 Pauli 固定见证。系统图换基可复用 O2M2.symmetric_polarization，并参考 O2M2.atlas_contains_quadratic_representatives 的完备性验证。 -/
def FilterFive_stmt : Prop :=
  ∀ (u : O2.Ket F 5) (hu : u ∈ quadraticRays 5) (hsize : (Finset.univ.filter fun x : O2.Bits 5 => u x ≠ 0).card = 32), u ∈ survivors ∨ ∃ label : SignedPauli 5, BadPauli label ∧ O2M2.pauliLinear 256 label.1 label.2 u = u

/-- Final0: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 0 的原生复算给出 24743 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final0_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (0 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final1: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 1 的原生复算给出 24742 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final1_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (1 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final2: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 2 的原生复算给出 24742 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final2_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (2 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final3: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 3 的原生复算给出 24749 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final3_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (3 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final4: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 4 的原生复算给出 24749 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final4_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (4 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final5: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 5 的原生复算给出 24749 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final5_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (5 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- Final6: 计算节点。将七个显式锚的 Clifford 轨道生成并归一化，得 224 条。固定锚 6 的原生复算给出 24749 个满秩无序三元组，交集张成秩最大为 4。任意倍数及交换另外两锚保持相同的 W。 -/
def Final6_stmt : Prop :=
  ∀ (v w : O2.Ket F 5) (hv : v ∈ survivors) (hw : w ∈ survivors), let columns : Fin 2 → O2.Ket F 5 := O2.parityKet 256
let W := Submodule.span F (Set.range columns ∪ {anchor (6 : Fin 7), v, w})
Module.finrank F W = 5 →
  Module.finrank F (Submodule.span F (survivors ∩ (W : Set (O2.Ket F 5)))) < 5

/-- FinalSym: 用 u 的轨道见证，取相应线性 Clifford 的逆。乘积仍是该型算子差一个非零全局相位，因每个 C′² = i。列平面不变的逐坐标公式沿用 O2M2.local_clifford_preserves_magic_plane，复振幅相位恒等式改用 256² = −1。 -/
def FinalSym_stmt : Prop :=
  ∀ (u : O2.Ket F 5) (hu : u ∈ survivors), ∃ (T : O2.Ket F 5 ≃ₗ[F] O2.Ket F 5) (kind : Fin 7) (scale : F),
  scale ≠ 0 ∧ T u = scale • anchor kind ∧
  T '' survivors ⊆ survivors ∧
  (Submodule.span F (Set.range (O2.parityKet (n := 5) (256 : F)))).map T.toLinearMap =
    Submodule.span F (Set.range (O2.parityKet (n := 5) (256 : F)))

/-- FinalNoFive: 假定覆盖，则五列张成 V 且维数 5。两奇偶列独立，商 V/U 由原子像张成且维数 3。选三个原子作其商基。把第一个锚送到七个代表之一，在换坐标后的 W 中五列仍独立并属于保留集，违背对应证书。 -/
def FinalNoFive_stmt : Prop :=
  ∀ (u : Fin 5 → O2.Ket F 5) (hu : ∀ j, u j ∈ survivors) (hi : LinearIndependent F u), ¬ (∀ b : Fin 2, O2.parityKet (256 : F) b ∈ Submodule.span F (Set.range u))

/-- Root: 反设秩小于 6 并取得独立五列高斯坐标，使用 O2.fermat_prime_gaussian_reduction。由 O2.ring_map_chart_and_parity_quotient 和 O2.quadratic_normal_form_is_stab 取得复、有限域的稳定子正规形以及两列的相容性。有限域固定见证反射到复数域，与坏 Pauli 排除矛盾。每个候选由支撑维数归入一个滤除节点，因此全部保留。归约后的族独立并覆盖两列，与末段障碍矛盾。 -/
def Root_stmt : Prop :=
  6 ≤ O2.stabRank (O2.magic 5)

end O2M3
