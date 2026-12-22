# GNU Make in WSL. Entry points in codes/ and Work/ include this file.
SHELL := /bin/bash
.DEFAULT_GOAL := help
ROOT_TK := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
export ROOT_TK
P ?= main
CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -pipe -Wall -Wextra
FORMAT ?= clang-format
export P CXX CXXFLAGS FORMAT FMT IN GEN ARGS REF N SEED REPEAT CASE T Q URL SUB
RUN = python3 "$(ROOT_TK)/Lab/run.py"
TK = "$(ROOT_TK)/tk"

.PHONY: help run build bench stress lab benches check new reset tk list deps find save sync status clean import-ac yosupo atcoder
help:
	@$(RUN) help

run build bench stress lab benches clean:
	@$(RUN) $@

check:
	@bash "$(ROOT_TK)/Lab/check.sh"

# Permite tanto "make tk lazy dsu" como "make tk T='lazy dsu'".
ifneq ($(filter tk new deps find list,$(firstword $(MAKECMDGOALS))),)
EXTRA_TK := $(wordlist 2,$(words $(MAKECMDGOALS)),$(MAKECMDGOALS))
export EXTRA_TK
ifneq ($(EXTRA_TK),)
.PHONY: $(EXTRA_TK)
$(EXTRA_TK): ; @:
endif
endif

new reset tk deps list find save:
	@$(RUN) $@

sync:
	@$(TK) sync

.PHONY: export-ac
import-ac atcoder export-ac:
	@python3 "$(ROOT_TK)/tools/judges.py" $(if $(filter atcoder,$@),--atcoder) $(if $(filter export-ac,$@),--extension) $(if $(DIR),"$(DIR)")
	@$(TK) sync

yosupo:
	@python3 "$(ROOT_TK)/tools/yosupo.py"
	@$(TK) sync

status:
	@git -C "$(ROOT_TK)" status -sb --untracked-files=normal
	@git -C "$(ROOT_TK)" log -1 --oneline
	@git -C "$(ROOT_TK)" rev-list --left-right --count HEAD...origin/main

# Explicit targets also work when the last build left an executable in cwd.
SOURCES := $(sort $(basename $(notdir $(wildcard *.cpp $(ROOT_TK)/Work/*.cpp))))
PROGRAMS := $(filter-out help run build bench stress lab benches check new reset tk list deps find save sync status clean import-ac yosupo atcoder $(EXTRA_TK),$(SOURCES))
.PHONY: $(PROGRAMS)
$(PROGRAMS):
	@$(RUN) run "$@"

# Shortcut for a template name without a matching solution.
.DEFAULT:
	@$(RUN) shortcut "$@"
