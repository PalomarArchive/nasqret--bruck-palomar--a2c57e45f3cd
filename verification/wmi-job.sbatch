#!/usr/bin/env bash
#SBATCH --job-name=bruck-palomar
#SBATCH --partition=cpu
#SBATCH --account=bnaskrecki
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=2
#SBATCH --mem=8G
#SBATCH --time=00:20:00
#SBATCH --export=ALL
#SBATCH --output=slurm-%j.out
#SBATCH --error=slurm-%j.err
set -euo pipefail
export PATH=/home/bnaskrecki/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin:$PATH
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
srun --cpu-bind=cores python3 input/wmi_verify.py
