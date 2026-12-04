import LeanWorkspace.Proofs.O2M2.Defs

open O2 Matrix
open scoped BigOperators

namespace O2M2

/-- PauliAlgebra: Pauli 的平方及交换子给出 Hermitian 条件及辛正交。按 O2.pauli 的相位约定。 -/
def PauliAlgebra_stmt : Prop :=
  ∀ {n : ℕ} (left right : O2.Bits n × O2.Bits n) (phase angle : ZMod 4), let P := pauliLinear Complex.I left phase
let Q := pauliLinear Complex.I right angle
P.comp P = ((-1 : ℂ) ^ (phase.val + (dotProduct left.1 left.2).val)) • LinearMap.id ∧
P.comp Q = ((-1 : ℂ) ^ (pairing left right).val) • (Q.comp P)

/-- Isotropic: 非零共同不动向量迫使固定它的 Pauli 两两对易。 -/
def Isotropic_stmt : Prop :=
  ∀ {n : ℕ} (s : O2.Ket ℂ n) (hs : s ≠ 0) (labels : Submodule (ZMod 2) (O2.Bits n × O2.Bits n)) (fixes : ∀ p ∈ labels, ∃ phase : ZMod 4, O2.pauli p.1 p.2 phase s = s), ∀ p ∈ labels, ∀ q ∈ labels, pairing p q = 0

/-- ReplaceLabel: Pauli 测量时保留对易标签。若配对在原标签空间上非零，则核余维一，再加上被测标签。 -/
def ReplaceLabel_stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] (L : Submodule (ZMod 2) V) (p : V) (pair : V →ₗ[ZMod 2] ZMod 2) (hp : pair p = 0) (hn : ∀ x ∈ L, pair x ≠ 0 → p ∉ L), let C := L ⊓ LinearMap.ker pair
let L' := if C = L then L else C ⊔ Submodule.span (ZMod 2) {p}
Module.finrank (ZMod 2) L' = Module.finrank (ZMod 2) L ∧ L' ≤ C ⊔ Submodule.span (ZMod 2) {p}

/-- Projection: 在 O2.IsStab 原定义中更新 Pauli 标签。负分支由 p 的相位加 2 固定。 -/
def Projection_stmt : Prop :=
  ∀ {n : ℕ} (p : O2.Bits n × O2.Bits n) (phase : ZMod 4) (hermitian : phase.val % 2 = (dotProduct p.1 p.2).val) (s : O2.Ket ℂ n) (hs : O2.IsStab s), let project : O2.Ket ℂ n →ₗ[ℂ] O2.Ket ℂ n := LinearMap.id - pauliLinear Complex.I p phase
let projected := project s
projected = 0 ∨ O2.IsStab projected

/-- SliceLabels: 保留平行于切片的位移并限制 Z 掩码。像的维数至少 n。若维数更大，取 n 维子空间即可。 -/
def SliceLabels_stmt : Prop :=
  ∀ {n : ℕ} (tail : O2.Bits n) (L : Submodule (ZMod 2) (O2.Bits (n + 1) × O2.Bits (n + 1))) (hdim : Module.finrank (ZMod 2) L = n + 1) (hiso : ∀ p ∈ L, ∀ q ∈ L, pairing p q = 0), ∃ M : Submodule (ZMod 2) (O2.Bits n × O2.Bits n),
  Module.finrank (ZMod 2) M = n ∧
  ∀ q ∈ M, ∃ p ∈ L, dotProduct (Fin.cons 1 tail) p.1 = 0 ∧
    q = (fun j => p.1 j.succ, fun j => p.2 j.succ + p.2 0 * tail j)

/-- Slice: 限制到仿射计算基超平面保留稳定子态或得零。直接复用 O2.IsStab 的标签空间。 -/
def Slice_stmt : Prop :=
  ∀ {n : ℕ} (tail : O2.Bits n) (offset : ZMod 2) (s : O2.Ket ℂ (n + 1)) (hs : O2.IsStab s), restrictPlane tail offset s = 0 ∨ O2.IsStab (restrictPlane tail offset s)

/-- BranchAtoms: 先投影再取四比特切片。四个标准 Pauli 均为 Hermitian。 -/
def BranchAtoms_stmt : Prop :=
  ∀ (kind : Fin 4) (s : O2.Ket ℂ 5) (hs : O2.IsStab s), branch Complex.I kind s = 0 ∨ O2.IsStab (branch Complex.I kind s)

/-- Conjugation: 核对 O2.pauli 顺序下 C′ 共轭的标签与相位。 -/
def Conjugation_stmt : Prop :=
  ∀ {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : O2.Bits n) (p : O2.Bits n × O2.Bits n) (phase : ZMod 4), let U := localClifford perm flips
let q := conjugated perm flips p phase
U.comp (pauliLinear Complex.I p phase) = (pauliLinear Complex.I q.1 q.2).comp U

/-- PlaneSymmetry: 位置置换保持 O2.parityKet 所用的权重。每个 C′ 将偶列送至 i 倍奇列，将奇列送至偶列。 -/
def PlaneSymmetry_stmt : Prop :=
  ∀ (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5), let U := localClifford perm flips
let plane := Submodule.span ℂ (Set.range (O2.parityKet (n := 5) Complex.I))
plane.map U = plane

/-- CliffordAtoms: 直接搬运 O2.IsStab 的标签空间。 -/
def CliffordAtoms_stmt : Prop :=
  ∀ {n : ℕ} (perm : Equiv.Perm (Fin n)) (flips : O2.Bits n) (s : O2.Ket ℂ n) (hs : O2.IsStab s), O2.IsStab (localClifford perm flips s)

/-- Orbit: 四个代表覆盖指定权重的所有 Hermitian 带号 Pauli。可运行有限标签检查。 用局部翻转消除 Y。若有纯 Z，再按需要翻转一处 Z 以改号。最后把 X、Z、I 各类位置排序。可生成至多 4096 个标签的见证，按输入 X 位掩码分 32 块核验。 用 Lean 内核归约核验，禁用 native_decide。 -/
def Orbit_stmt : Prop :=
  ∀ (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4) (hermitian : phase.val % 2 = (dotProduct p.1 p.2).val) (hweights : branchWeights p), ∃ (perm : Equiv.Perm (Fin 5)) (flips : O2.Bits 5) (kind : Fin 4), conjugated perm flips p phase = representative kind

/-- Transport: 把使第一原子不动的 Pauli 搬到标准代表，同时保持整个奇偶平面覆盖。 -/
def Transport_stmt : Prop :=
  ∀ (atoms : Fin 4 → O2.Ket ℂ 5) (hs : ∀ j, O2.IsStab (atoms j)) (hp : ∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range atoms)) (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4) (hw : branchWeights p) (hfix : O2.pauli p.1 p.2 phase (atoms 0) = atoms 0), ∃ (kind : Fin 4) (transformed : Fin 4 → O2.Ket ℂ 5),
  (∀ j, O2.IsStab (transformed j)) ∧
  (∀ b : Fin 2, O2.parityKet Complex.I b ∈ Submodule.span ℂ (Set.range transformed)) ∧
  pauliLinear Complex.I (representative kind).1 (representative kind).2 (transformed 0) = transformed 0

/-- ChartLow: 计算节点。支撑维数 0–2。每个系统支撑与对称极化矩阵都容许至少一条所选四类中的 Pauli 标签。判据只涉及线性方向和极化矩阵。 最多 5,281 个 (pivot, dirs, B) 输入。只枚举非枢轴二进制条目及 B 的上三角。每行证书打包 delta 和 mask 两个短掩码。核内用 XOR 和 AND 核验各枢轴列的点积及权重。按维数、枢轴子集和 B 的高位分块，每块至多 4096 项。由线性映射在单位基向量上的值还原 B。 用 Lean 内核归约核验，禁用 native_decide。 -/
def ChartLow_stmt : Prop :=
  ∀ (d : ℕ) (hsize : d ≤ 2) (pivot : Fin d → Fin 5) (dirs : Fin d → O2.Bits 5) (hp : StrictMono pivot) (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (symm : ∀ x y, dotProduct (B x) y = dotProduct (B y) x), ∃ (delta : O2.Bits d) (mask : O2.Bits 5),
  let shift := ∑ j, delta j • dirs j
  (∀ j, dotProduct mask (dirs j) = B delta j) ∧ branchWeights (shift, mask)

/-- ChartOdd: 计算节点。支撑维数 3 或 5。每个系统支撑与对称极化矩阵都容许至少一条所选四类中的 Pauli 标签。判据只涉及线性方向和极化矩阵。 最多 73,728 个 (pivot, dirs, B) 输入。只枚举非枢轴二进制条目及 B 的上三角。每行证书打包 delta 和 mask 两个短掩码。核内用 XOR 和 AND 核验各枢轴列的点积及权重。按维数、枢轴子集和 B 的高位分块，每块至多 4096 项。由线性映射在单位基向量上的值还原 B。 用 Lean 内核归约核验，禁用 native_decide。 -/
def ChartOdd_stmt : Prop :=
  ∀ (d : ℕ) (hsize : d = 3 ∨ d = 5) (pivot : Fin d → Fin 5) (dirs : Fin d → O2.Bits 5) (hp : StrictMono pivot) (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (symm : ∀ x y, dotProduct (B x) y = dotProduct (B y) x), ∃ (delta : O2.Bits d) (mask : O2.Bits 5),
  let shift := ∑ j, delta j • dirs j
  (∀ j, dotProduct mask (dirs j) = B delta j) ∧ branchWeights (shift, mask)

/-- ChartFour: 计算节点。支撑维数 4。每个系统支撑与对称极化矩阵都容许至少一条所选四类中的 Pauli 标签。判据只涉及线性方向和极化矩阵。 最多 81,920 个 (pivot, dirs, B) 输入。只枚举非枢轴二进制条目及 B 的上三角。每行证书打包 delta 和 mask 两个短掩码。核内用 XOR 和 AND 核验各枢轴列的点积及权重。按维数、枢轴子集和 B 的高位分块，每块至多 4096 项。由线性映射在单位基向量上的值还原 B。 用 Lean 内核归约核验，禁用 native_decide。 -/
def ChartFour_stmt : Prop :=
  ∀ (d : ℕ) (hsize : d = 4) (pivot : Fin d → Fin 5) (dirs : Fin d → O2.Bits 5) (hp : StrictMono pivot) (hd : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (symm : ∀ x y, dotProduct (B x) y = dotProduct (B y) x), ∃ (delta : O2.Bits d) (mask : O2.Bits 5),
  let shift := ∑ j, delta j • dirs j
  (∀ j, dotProduct mask (dirs j) = B delta j) ∧ branchWeights (shift, mask)

/-- PolarSymmetry: O2.quadratic_phase_polarization 的极化配对对称。 -/
def PolarSymmetry_stmt : Prop :=
  ∀ {d : ℕ} (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2), ∃ B : O2.Bits d →ₗ[ZMod 2] O2.Bits d,
  (∀ x y, O2.quadraticPhase phase quad (x + y) = O2.quadraticPhase phase quad x +
    O2.quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val) ∧
  (∀ x y, dotProduct (B x) y = dotProduct (B y) x)

/-- ChartFixes: 二次相位极化指定了稳定子标签上的 Z 掩码，并允许唯一的固定相位。沿用 O2.quadratic_normal_form_is_stab 中的坐标证明。 -/
def ChartFixes_stmt : Prop :=
  ∀ {n d : ℕ} (pivot : Fin d → Fin n) (base : O2.Bits n) (dirs : Fin d → O2.Bits n) (phase : Fin d → ZMod 4) (quad : Fin d → Fin d → ZMod 2) (hbase : ∀ j, base (pivot j) = 0) (hdirs : ∀ j k, dirs j (pivot k) = if j = k then 1 else 0) (B : O2.Bits d →ₗ[ZMod 2] O2.Bits d) (hpolar : ∀ x y, O2.quadraticPhase phase quad (x + y) = O2.quadraticPhase phase quad x + O2.quadraticPhase phase quad y + 2 * (dotProduct (B y) x).val) (delta : O2.Bits d) (mask : O2.Bits n) (hm : ∀ j, dotProduct mask (dirs j) = B delta j), let s := O2.quadraticKet Complex.I pivot base dirs phase quad
∃ angle : ZMod 4, O2.pauli (∑ j, delta j • dirs j) mask angle s = s

/-- AllAtoms: 用 O2.stab_has_quadratic_normal_form 及 O2.ring_map_chart_and_parity_quotient 取复数系统坐标。各支撑维数的证书给出一条可排除的 Pauli 标签。 -/
def AllAtoms_stmt : Prop :=
  ∀ (s : O2.Ket ℂ 5) (hs : O2.IsStab s), ∃ (p : O2.Bits 5 × O2.Bits 5) (phase : ZMod 4), branchWeights p ∧ O2.pauli p.1 p.2 phase s = s

/-- Atlas: 四比特有限域系统坐标表覆盖全部 O2.IsQuadraticKet 代表。 -/
def Atlas_stmt : Prop :=
  ∀ (u : O2.Ket F 4) (hu : O2.IsQuadraticKet 256 u), u ∈ atlas4

/-- KeySpec: 项目射线键由归一化和无损进制编码组成。用 O2.zero_minors_iff_scalar_multiple、O2.normalize_projective_representatives，并从 O2.fermat_prime_gaussian_reduction 安装局部域实例。 -/
def KeySpec_stmt : Prop :=
  ∀ (u v : O2.Ket F 4) (hu : u ≠ 0) (hv : v ≠ 0), radixKey u ≠ 0 ∧ (radixKey (projectiveNormalize u) = radixKey (projectiveNormalize v) ↔ O2.MinorsZero u v)

/-- SortedCertificate: 排序后跨两个位置的项目键必须不同。套用 O2.sorted_projective_runs_bound。 -/
def SortedCertificate_stmt : Prop :=
  ∀ (rows : List (ℕ × ℕ)) (ordered : rows.Pairwise (fun a b => a.1 ≤ b.1)) (unique : rows.Nodup) (windows : (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true), ∀ key u v w : ℕ, (key, u) ∈ rows → (key, v) ∈ rows → (key, w) ∈ rows → u = v ∨ u = w ∨ v = w

/-- Buckets0: 计算节点。四比特表中没有原子落入投影后的目标平面。原生复算的项目桶最大为 2。系统表有 62,480 个坐标图，去重后得到 36,720 条射线。核验每个图的商非零、表的完整性及排序窗口。按每块至多 4096 行分批归约，核验跨块窗口。用 Lean 内核归约核验，禁用 native_decide。 -/
def Buckets0_stmt : Prop :=
  let images := atlas4.map (branchQuotient (256 : F) (0 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true

/-- Buckets1: 计算节点。四比特表中没有原子落入投影后的目标平面。原生复算的项目桶最大为 1。系统表有 62,480 个坐标图，去重后得到 36,720 条射线。核验每个图的商非零、表的完整性及排序窗口。按每块至多 4096 行分批归约，核验跨块窗口。用 Lean 内核归约核验，禁用 native_decide。 -/
def Buckets1_stmt : Prop :=
  let images := atlas4.map (branchQuotient (256 : F) (1 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true

/-- Buckets2: 计算节点。四比特表中没有原子落入投影后的目标平面。原生复算的项目桶最大为 2。系统表有 62,480 个坐标图，去重后得到 36,720 条射线。核验每个图的商非零、表的完整性及排序窗口。按每块至多 4096 行分批归约，核验跨块窗口。用 Lean 内核归约核验，禁用 native_decide。 -/
def Buckets2_stmt : Prop :=
  let images := atlas4.map (branchQuotient (256 : F) (2 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true

/-- Buckets3: 计算节点。四比特表中没有原子落入投影后的目标平面。原生复算的项目桶最大为 1。系统表有 62,480 个坐标图，去重后得到 36,720 条射线。核验每个图的商非零、表的完整性及排序窗口。按每块至多 4096 行分批归约，核验跨块窗口。用 Lean 内核归约核验，禁用 native_decide。 -/
def Buckets3_stmt : Prop :=
  let images := atlas4.map (branchQuotient (256 : F) (3 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true

/-- FiniteObstruction: 从四张证书取得每个标准分支的零像及三重碰撞障碍。 -/
def FiniteObstruction_stmt : Prop :=
  ∀ (kind : Fin 4) (u v w : O2.Ket F 4) (hu : O2.IsQuadraticKet 256 u) (hv : O2.IsQuadraticKet 256 v) (hw : O2.IsQuadraticKet 256 w), let Q := branchQuotient (256 : F) kind
Q u ≠ 0 ∧ (O2.MinorsZero (Q u) (Q v) → O2.MinorsZero (Q u) (Q w) →
  O2.MinorsZero u v ∨ O2.MinorsZero u w ∨ O2.MinorsZero v w)

/-- Pivots: 计算节点。四个 2×2 枢轴子式在有限域内皆非零。 只需要四个分支各两个坐标的闭式核归约。 用 Lean 内核归约核验，禁用 native_decide。 -/
def Pivots_stmt : Prop :=
  ∀ (kind : Fin 4), let cols := target (256 : F) kind
let rows := pivotRows kind
cols 0 (rows 0) * cols 1 (rows 1) ≠ cols 0 (rows 1) * cols 1 (rows 0)

/-- QuotientDimension: 用 2×2 枢轴得到独立性。将 O2.dimension_of_projected_cover 应用于分母消去后的商映射。沿用 O2.small_parity_cover_has_small_quotient 的维数推理。 -/
def QuotientDimension_stmt : Prop :=
  ∀ {K : Type} [Field K] {n k : ℕ} (cols : Fin 2 → O2.Ket K n) (rows : Fin 2 → O2.Bits n) (hd : cols 0 (rows 0) * cols 1 (rows 1) ≠ cols 0 (rows 1) * cols 1 (rows 0)) (atoms : Fin k → O2.Ket K n) (hspan : ∀ b, cols b ∈ Submodule.span K (Set.range atoms)), let Q := quotientPair cols rows
2 ≤ k ∧ (k ≤ 2 → ∀ j, Q (atoms j) = 0) ∧
  (k ≤ 3 → ∀ i j, O2.MinorsZero (Q (atoms i)) (Q (atoms j)))

/-- BaseChange: 投影、目标列和商均以整系数多项式给出，兼容高斯整数到复数及有限域的映射。 -/
def BaseChange_stmt : Prop :=
  ∀ {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (imag : R) (kind : Fin 4), (∀ b x, ρ (target imag kind b x) = target (ρ imag) kind b x) ∧
  ∀ u x, ρ (branchQuotient imag kind u x) = branchQuotient (ρ imag) kind (fun y => ρ (u y)) x

/-- ReflectRays: O2.reduction_reflects_phase_alphabet_minors 使四相位原子的射线相等可从有限域反射回复数。 -/
def ReflectRays_stmt : Prop :=
  ∀ {n : ℕ} (ρ : GaussianInt →+* F) (hρ : ρ ⟨0, 1⟩ = 256) (u v : O2.Ket GaussianInt n) (hu : O2.IsQuadraticKet ⟨0, 1⟩ u) (hv : O2.IsQuadraticKet ⟨0, 1⟩ v) (h : O2.MinorsZero (fun x => ρ (u x)) (fun x => ρ (v x))), O2.MinorsZero (fun x => (u x : ℂ)) (fun x => (v x : ℂ))

/-- ComplexObstruction: 用 O2.fermat_prime_gaussian_reduction 取高斯整数的模映射。用 O2.ring_map_chart_and_parity_quotient 保持正规形。复数上的商零式和子式零式先拉回高斯整数再约化。 -/
def ComplexObstruction_stmt : Prop :=
  ∀ (kind : Fin 4) (u v w : O2.Ket GaussianInt 4) (hu : O2.IsQuadraticKet ⟨0, 1⟩ u) (hv : O2.IsQuadraticKet ⟨0, 1⟩ v) (hw : O2.IsQuadraticKet ⟨0, 1⟩ w), let uc : O2.Ket ℂ 4 := fun x => u x
let vc : O2.Ket ℂ 4 := fun x => v x
let wc : O2.Ket ℂ 4 := fun x => w x
let Q := branchQuotient Complex.I kind
(target Complex.I kind 0 (pivotRows kind 0) * target Complex.I kind 1 (pivotRows kind 1) ≠
  target Complex.I kind 0 (pivotRows kind 1) * target Complex.I kind 1 (pivotRows kind 0)) ∧
Q uc ≠ 0 ∧ (O2.MinorsZero (Q uc) (Q vc) → O2.MinorsZero (Q uc) (Q wc) →
  O2.MinorsZero uc vc ∨ O2.MinorsZero uc wc ∨ O2.MinorsZero vc wc)

/-- NoThree: 标准负分支没有至多三个原子的复数覆盖。用 O2.stab_has_quadratic_normal_form、O2.zero_minors_iff_scalar_multiple 和 O2.quadratic_normal_form_is_stab。 -/
def NoThree_stmt : Prop :=
  ∀ (kind : Fin 4) (atoms : Fin 3 → O2.Ket ℂ 4) (hs : ∀ j, atoms j = 0 ∨ O2.IsStab (atoms j)), ¬ ∀ b : Fin 2, target Complex.I kind b ∈ Submodule.span ℂ (Set.range atoms)

/-- NoFour: 用 O2.pauli_cover_gives_gaussian_plane_cover 提取四条高斯原子及其奇偶覆盖。用 O2.ring_map_chart_and_parity_quotient 和 O2.quadratic_normal_form_is_stab 得到复数原子的稳定性。选第一原子的固定 Pauli，搬到标准代表并消去此项。 -/
def NoFour_stmt : Prop :=
  ¬ O2.StabCover (O2.magic 5) 4

/-- RankCriterion: 补入计算基原子可把任意较小覆盖扩成四项。全体计算基向量提供一个有限覆盖。每条计算基射线由 O2.quadratic_normal_form_is_stab 的零维图得到。 -/
def RankCriterion_stmt : Prop :=
  5 ≤ O2.stabRank (O2.magic 5) ↔ ¬ O2.StabCover (O2.magic 5) 4

/-- Root: GOAL.md 的原样根命题。O2.stabRank 是所有覆盖大小的自然数下确界。 -/
def Root_stmt : Prop :=
  5 ≤ O2.stabRank (O2.magic 5)

end O2M2
